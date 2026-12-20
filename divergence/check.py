"""Verify the divergence bound with core Lean 4.9.0 and standard Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("DivCounting DivGram DivGain DivClasses DivParams DivRows "
           "DivPartition DivMain DivMinimum").split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Compile the public specification before seeing any theorem or notation from the proof.
SPEC = """
namespace TestSpec
def Covers (n k a : Nat) (t : Fin n → Fin k → Fin a) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ x y : Fin a, ∃ r : Fin n, t r i = x ∧ t r j = y
def Statement : Prop :=
  ∀ (n a b : Nat) (t : Fin n → Fin (a+2) → Fin a),
  Covers n (a+2) a t → 1000 ≤ b → 2^(b^499) ≤ a →
  (b : Int)^3 * (a : Int)^2 < ((n : Int) - (a : Int)^2)^3
def Possible (a n : Nat) : Prop :=
  ∃ t : Fin n → Fin (a+2) → Fin a, Covers n (a+2) a t
def Minimum (a n : Nat) : Prop :=
  Possible a n ∧ ∀ m, Possible a m → n ≤ m
def Tail : Prop :=
  ∀ b : Nat, ∃ V : Nat, ∀ a : Nat, V ≤ a →
    ∃ e : Nat, Minimum a (a*a+e) ∧ b^3 * a^2 < e^3
def LogBound : Prop :=
  ∀ a k : Nat, 1000 ≤ k → 2^(k^500) ≤ a →
    ∃ e L : Nat, Minimum a (a*a+e) ∧ a < 2^(L^500) ∧ L^3 * a^2 < e^3
end TestSpec
"""
CONSUMER = """
import AuditSpec
import DivMinimum
namespace Verify
theorem coverage_exact : @DivLean.IsCoveringArray =
    (fun {n a : Nat} => TestSpec.Covers n (a+2) a) := rfl
theorem statement_exact : TestSpec.Statement := DivLean.covering_array_divergence

theorem no_subtraction (e a b : Nat) (t : Fin (a*a+e) → Fin (a+2) → Fin a)
    (hc : TestSpec.Covers (a*a+e) (a+2) a t)
    (hb : 1000 ≤ b) (ha : 2^(b^499) ≤ a) : b*b*b*(a*a) < e*e*e := by
  have h := DivLean.covering_array_divergence _ a b t hc hb ha
  have hcast : ((a*a+e : Nat) : Int) - (a:Int)^2 = e := by
    simp [Int.pow_succ, DivCounting.int_pow_zero]
    omega
  rw [hcast] at h
  apply Int.ofNat_lt.mp
  simpa only [Int.ofNat_mul, Int.pow_succ, DivCounting.int_pow_zero, Int.one_mul] using h

theorem least (a : Nat) : TestSpec.Minimum a (a*a + DivLean.excess a) := by
  have h : TestSpec.Minimum a (DivLean.can a) := DivLean.can_spec a
  rw [DivLean.row_count] at h
  simpa [Nat.pow_succ] using h

theorem tail : TestSpec.Tail := by
  intro b
  obtain ⟨V,h⟩ := DivLean.divergence b
  exact ⟨V, fun a ha => ⟨_, least a, h a ha⟩⟩

theorem logarithmic : TestSpec.LogBound := by
  intro a k hk ha
  obtain ⟨L,lo,hi⟩ := DivLean.log_witness a k hk ha
  exact ⟨_, L, least a, lo, hi⟩
#print axioms coverage_exact
#print axioms statement_exact
#print axioms no_subtraction
#print axioms least
#print axioms tail
#print axioms logarithmic
end Verify
"""


def require(test, label):
    if not test:
        raise ValueError(label)


def array_checks():
    """Small diagnostics for ordered pairs, multiplicities and full row sums."""
    count = 0
    for v in range(2, 6):
        k = v + 2
        cols = range(k)
        pairs = list(permutations(cols, 2))
        base = [tuple(x if i == j else y for j in cols)
                for i, x, y in product(cols, range(v), range(v))]
        zeros = (0,) * k
        sparse = (1,) + (0,) * (k-1)
        bad = [r for r in base if r[:2] != (0, 1)]
        require(len(set(r[:2] for r in bad)) == v*v-1, "missing pair control")
        for rows in (base, base+[zeros]*19, base+[sparse]*23+[zeros]):
            n = len(rows)
            extra = n - v*v
            freq = [Counter(r[i] for r in rows) for i in cols]
            cells = {(i, j): Counter((r[i], r[j]) for r in rows) for i,j in pairs}
            require(all(len(c) == v*v for c in cells.values()), "coverage")
            weight = Fraction()
            for idx, r in enumerate(rows):
                h = sum(freq[i][r[i]] - v for i in cols)
                d = [cells[i,j][r[i],r[j]]-1 for i,j in pairs]
                weight += sum(Fraction(x, x+1) for x in d)
                p = [sum(x == y for x,y in zip(r,s))-1-v*(idx == j)
                     for j,s in enumerate(rows)]
                require(p[idx] == 1, "diagonal")
                require(sum(p) == v-extra+h, "row sum")
                require(sum(x*x for x in p) == sum(d)-v+2+extra-h, "square sum")
            require(weight == k*(k-1)*extra, "ordered weight")
            count += 1
    print(f"Passed the counting checks on {count} indexed arrays.")


def compile_one(directory, lean, name, source):
    path = directory / (name + ".lean")
    path.write_bytes(source)
    cmd = [lean, "--trust=0", "-j", "1", "-o", name + ".olean", path.name]
    env = dict(os.environ, LEAN_PATH=str(directory), LEAN_SRC_PATH=str(directory))
    result = subprocess.run(cmd, cwd=directory, env=env, encoding="utf8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout
    if result.returncode or "warning:" in log or "sorry" in log:
        raise RuntimeError(name + "\n" + log)
    for axioms in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log):
        require(set(map(str.strip, axioms.split(","))) <= ALLOWED, axioms)
    print("Checked", name, flush=True)
    return log


def main():
    require(1001**499 < 2*1000**499, "exact ceiling comparison")
    array_checks()
    lean = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else shutil.which("lean")
    require(lean, "Install Lean 4.9.0 or pass the executable path.")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, encoding="utf8")
    require("version 4.9.0," in version, version)
    print(version.strip())
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        directory = Path(temp)
        compile_one(directory, lean, "AuditSpec", SPEC.encode())
        for name in MODULES:
            compile_one(directory, lean, name, (ROOT / (name+".lean")).read_bytes())
        log = compile_one(directory, lean, "AuditConsumer", CONSUMER.encode())
        require("'Verify.coverage_exact' does not depend on any axioms" in log, log)
        for name in ("statement_exact", "no_subtraction", "least", "tail", "logarithmic"):
            match = re.search(r"'Verify\." + name + r"' depends on axioms:\s*\[([^\]]*)\]", log)
            require(match and set(map(str.strip, match[1].split(","))) == ALLOWED, log)
        print(log.strip())
    print("All checks passed.")


if __name__ == "__main__":
    main()
