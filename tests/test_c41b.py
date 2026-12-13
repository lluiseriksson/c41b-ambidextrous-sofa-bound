#!/usr/bin/env python3
"""
Full pytest verification and adversarial negative-control suite for C_41b <= 431/250 = 1.724.
Run with: pytest -q -W error tests/test_c41b.py
"""

import ast
import gzip
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf  # noqa: E402

TREE_GZ = ROOT / "cert" / "tree.bin.gz"
CPP_BIN = ROOT / "verify" / "verifier_exact"


def _raw_tree():
    return gzip.decompress(TREE_GZ.read_bytes())


def _write_gz(tmp_path, name, data):
    p = tmp_path / name
    p.write_bytes(gzip.compress(data))
    return p


def _find_first_opcode(raw, target_tag):
    """Walk preorder tree to find exact byte offset of first occurrence of target_tag."""
    pos = 0
    stack = [2]
    while stack:
        curK = stack.pop()
        if pos >= len(raw):
            return None
        tag = raw[pos]
        if tag == target_tag:
            return pos
        pos += 1
        if tag in (0x00, 0x0F):
            continue
        elif tag == 0x10:
            pos += 16
            stack.append(4)
        elif tag == 0x11:
            pos += 8
            stack.append(5)
        elif 1 <= tag <= 2 * curK - 1:
            stack.append(curK)
            stack.append(curK)
        else:
            return None
    return None


def test_01_ast_purity_zero_float_python():
    src = (ROOT / "src" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    flits = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    fcalls = [
        n
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    banned = {"math", "numpy", "scipy", "mpmath", "decimal"}
    fimps = [
        n
        for n in ast.walk(tree)
        if (isinstance(n, ast.Import) and any(a.name.split(".")[0] in banned for a in n.names))
        or (isinstance(n, ast.ImportFrom) and n.module and n.module.split(".")[0] in banned)
    ]
    assert (len(flits), len(fcalls), len(fimps)) == (0, 0, 0)


def test_02_zero_float_cpp_verifier():
    src = (ROOT / "verify" / "verifier_exact.cpp").read_text(encoding="utf-8")
    assert not re.search(r"\b(double|float)\b", src)


def test_03_lean_python_constant_parity():
    lean_red = (ROOT / "lean" / "C41bSofa" / "Reduction.lean").read_text(encoding="utf-8")
    for pattern in [
        r"def T_bound : Q := mkQ 431 250",
        r"def c_plus : Q := mkQ 504 865",
        r"def s_plus : Q := mkQ 703 865",
        r"def c_1 : Q := mkQ 91 109",
        r"def s_1 : Q := mkQ 60 109",
        r"def c_2 : Q := mkQ 21 29",
        r"def s_2 : Q := mkQ 20 29",
        r"def root_h0_lo : Q := mkQ \(-7\) 5",
        r"def root_x1_lo : Q := mkQ \(-9\) 5",
        r"def root_x1_hi : Q := ofInt 5",
        r"def root_h1_hi : Q := mkQ 12 5",
    ]:
        assert re.search(pattern, lean_red), f"Missing Lean constant parity: {pattern}"


def test_04_hp_check_50_digit():
    out = subprocess.check_output([sys.executable, str(ROOT / "src" / "hp_check.py")], text=True)
    data = json.loads(out)
    assert data["pass"] is True
    assert float(data["pat2026_witness_abs_err"]) < 1e-45


def test_05_stdlib_fraction_vs_flint_parity():
    r_flint = vzf.verify_certificate(str(TREE_GZ), jobs=1, max_tasks=12, use_stdlib=False)
    r_stdlib = vzf.verify_certificate(str(TREE_GZ), jobs=1, max_tasks=12, use_stdlib=True)
    assert r_flint["pass"] is True
    assert r_stdlib["pass"] is True
    assert r_flint["total_leaves"] == r_stdlib["total_leaves"]
    assert r_flint["leaves_fat"] == r_stdlib["leaves_fat"]
    assert r_flint["leaves_tan"] == r_stdlib["leaves_tan"]


# ---- 12 Adversarial Negative Controls ----


def test_neg01_bound_below_relaxation_sup():
    r = vzf.verify_certificate(str(TREE_GZ), T_num=1715, T_den=1000, jobs=1, max_tasks=1)
    assert r["pass"] is False


def test_neg02_bound_below_strip_cutoff():
    r = vzf.verify_certificate(str(TREE_GZ), T_num=865, T_den=504, jobs=1, max_tasks=1)
    assert r["pass"] is False


def test_neg03_non_unit_angle():
    r = vzf.verify_certificate(str(TREE_GZ), c0_num=503, c0_den=865, jobs=1, max_tasks=1)
    assert r["pass"] is False


def test_neg04_flipped_corridor_type():
    # Task 80 is the first subtree containing a K=2->K=4 (0x10) promote; flipping C2 must fail
    r = vzf.verify_certificate(str(TREE_GZ), flip_c2=True, jobs=4, max_tasks=81)
    assert r["pass"] is False


def test_neg05_truncated_tree(tmp_path):
    raw = _raw_tree()
    bad = _write_gz(tmp_path, "trunc.bin.gz", raw[:-10])
    r = vzf.verify_certificate(str(bad), jobs=1)
    assert r["pass"] is False


def test_neg06_trailing_byte(tmp_path):
    raw = _raw_tree()
    bad = _write_gz(tmp_path, "trail.bin.gz", raw + b"\x00")
    r = vzf.verify_certificate(str(bad), jobs=1)
    assert r["pass"] is False


def test_neg07_collapsed_root_to_leaf(tmp_path):
    bad = _write_gz(tmp_path, "root_leaf.bin.gz", b"\x00")
    r = vzf.verify_certificate(str(bad), jobs=1)
    assert r["pass"] is False


def test_neg08_invalid_symmetry_prune_at_root(tmp_path):
    bad = _write_gz(tmp_path, "root_sym.bin.gz", b"\x0f")
    r = vzf.verify_certificate(str(bad), jobs=1)
    assert r["pass"] is False


def test_neg09_corrupted_split_dim_out_of_range(tmp_path):
    # At root K=2 (D=3), tag 0x05 (dim 4) is illegal
    bad = _write_gz(tmp_path, "bad_dim.bin.gz", b"\x05\x00\x00")
    r = vzf.verify_certificate(str(bad), jobs=1)
    assert r["pass"] is False


def test_neg10_shrunk_promote_clamp_rejected(tmp_path):
    raw = bytearray(_raw_tree())
    off = _find_first_opcode(raw, 0x10)
    assert off is not None
    # Shrink hiA2 drastically so it fails exact surviving-hull enclosure
    loA2, hiA2, loB2, hiB2 = struct.unpack_from("<hhhh", raw, off + 1)
    struct.pack_into("<hhhh", raw, off + 1, loA2, loA2, loB2, hiB2)
    bad = _write_gz(tmp_path, "bad_clamp.bin.gz", bytes(raw))
    r = vzf.verify_certificate(str(bad), jobs=4, max_tasks=81)
    assert r["pass"] is False
    assert r["first_fail_code"] == 5


def test_neg11_unknown_opcode_rejected(tmp_path):
    bad = _write_gz(tmp_path, "bad_op.bin.gz", b"\xfe")
    r = vzf.verify_certificate(str(bad), jobs=1)
    assert r["pass"] is False


def test_neg12_cpp_verifier_rejects_negative_controls(tmp_path):
    if not CPP_BIN.exists():
        pytest.skip("C++ exact verifier binary not built")
    # Check C++ verifier rejects root leaf, root sym, truncated, non-unit angle, below-strip bound
    for name, payload, extra in [
        ("c_leaf.bin.gz", b"\x00", ["431", "250"]),
        ("c_sym.bin.gz", b"\x0f", ["431", "250"]),
        ("c_trail.bin.gz", _raw_tree() + b"\x00", ["431", "250"]),
        ("c_strip.bin.gz", b"\x00", ["865", "504"]),
        ("c_ang.bin.gz", b"\x00", ["431", "250", "503", "865"]),
    ]:
        p = _write_gz(tmp_path, name, payload)
        proc = subprocess.run([str(CPP_BIN), str(p)] + extra, capture_output=True, text=True)
        assert proc.returncode != 0, f"C++ verifier unexpectedly accepted {name}"
