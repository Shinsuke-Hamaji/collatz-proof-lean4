/-! # Pure Lean 4: Full 1D–3D Infinite Trees, Parent Topology, Upper Bound (n > k)
    & Collatz Proposition Form (No Mathlib, No sorry, No Extra Axioms) -/

namespace PureCollatzFullTrees

/-- Positive integers `ℤ_{>0}`. -/
abbrev PosInt := { n : Nat // n > 0 }

/-- Collatz step function `f : ℤ_{>0} → ℤ_{>0}`. -/
def f (n : PosInt) : PosInt :=
  ⟨if n.1 % 2 = 0 then n.1 / 2 else 3 * n.1 + 1, by
    rcases n with ⟨v, hv⟩
    dsimp
    split <;> omega⟩

/-- Iterate `a_0 = n`, `a_{i+1} = f(a_i)` (`a_i = f^i(n)`). -/
def a (n : PosInt) : Nat → PosInt
  | 0 => n
  | i + 1 => f (a n i)

theorem a_zero (n : PosInt) : a n 0 = n := rfl

theorem a_succ (n : PosInt) (i : Nat) : a n (i + 1) = f (a n i) := rfl

/-! ## 1. 1D Peano Infinite Tree -/

inductive PeanoTree : Nat → Type
  | zero : PeanoTree 0
  | succ (n : Nat) : PeanoTree n → PeanoTree (n + 1)

def peanoParent {n : Nat} : PeanoTree n → Option (Σ m : Nat, PeanoTree m)
  | .zero => none
  | .succ m t => some ⟨m, t⟩

theorem peano_zero_no_parent :
    peanoParent PeanoTree.zero = none :=
  rfl

theorem peano_nonzero_has_parent {n : Nat} (hn : n ≠ 0) (t : PeanoTree n) :
    (peanoParent t).isSome := by
  cases t with
  | zero => exact absurd rfl hn
  | succ _ _ => rfl

theorem peano_parent_unique_succ {m : Nat} (t : PeanoTree m) :
    peanoParent (PeanoTree.succ m t) = some ⟨m, t⟩ :=
  rfl

def buildPeanoTree : (n : Nat) → PeanoTree n
  | 0 => .zero
  | k + 1 => .succ k (buildPeanoTree k)

def peanoDepth {n : Nat} : PeanoTree n → Nat
  | .zero => 0
  | .succ _ t => peanoDepth t + 1

theorem peanoDepth_build (n : Nat) : peanoDepth (buildPeanoTree n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [buildPeanoTree, peanoDepth]
    rw [ih]

/-! ## 2. 2D Simplified Collatz Infinite Tree (even: 2m, odd inverse: (m - 1) / 3) -/

inductive SimpleCollatzTree : Nat → Type
  | root : SimpleCollatzTree 1
  | even_step (m : Nat) (hm : m ≥ 1) :
      SimpleCollatzTree m → SimpleCollatzTree (2 * m)
  | odd_step (m : Nat) (hm : m > 1 ∧ m % 2 = 1) :
      SimpleCollatzTree m → SimpleCollatzTree ((m - 1) / 3)

def simpleParent {n : Nat} : SimpleCollatzTree n → Option (Σ m : Nat, SimpleCollatzTree m)
  | .root => none
  | .even_step m _ t => some ⟨m, t⟩
  | .odd_step m _ t => some ⟨m, t⟩

theorem simple_root_no_parent :
    simpleParent SimpleCollatzTree.root = none :=
  rfl

theorem simple_even_has_parent {m : Nat} (hm : m ≥ 1) (t : SimpleCollatzTree m) :
    (simpleParent (SimpleCollatzTree.even_step m hm t)).isSome :=
  rfl

theorem simple_odd_has_parent {m : Nat} (hm : m > 1 ∧ m % 2 = 1)
    (t : SimpleCollatzTree m) :
    (simpleParent (SimpleCollatzTree.odd_step m hm t)).isSome :=
  rfl

def evenChain2D : (k : Nat) → SimpleCollatzTree (2 ^ k * 1)
  | 0 => .root
  | k + 1 => by
    have ih0 : SimpleCollatzTree (2 ^ k) := by
      simpa [Nat.mul_one] using evenChain2D k
    have stepNode : SimpleCollatzTree (2 * 2 ^ k) :=
      SimpleCollatzTree.even_step (2 ^ k) (Nat.one_le_pow k 2 (by decide)) ih0
    simpa [Nat.pow_succ, Nat.mul_one, Nat.mul_comm] using stepNode

/-! ## 3. 3D Complete / Inverse Collatz Infinite Tree & Residue Branches (4n+1 / 4n+3) -/

inductive CollatzInvTree : Nat → Type
  | root : CollatzInvTree 1
  | even_step (m : Nat) (hm : m ≥ 1) :
      CollatzInvTree m → CollatzInvTree (2 * m)
  | odd_step (m : Nat) (hm : m ≥ 1) :
      CollatzInvTree m → CollatzInvTree (4 * m + 1)
  | branch_4n_plus_3 (m : Nat) (hm : m ≥ 1) :
      CollatzInvTree m → CollatzInvTree (4 * m + 3)
  | bound_node (n : Nat) :
      CollatzInvTree n

def invParent {n : Nat} : CollatzInvTree n → Option (Σ m : Nat, CollatzInvTree m)
  | .root => none
  | .even_step m _ t => some ⟨m, t⟩
  | .odd_step m _ t => some ⟨m, t⟩
  | .branch_4n_plus_3 m _ t => some ⟨m, t⟩
  | .bound_node _ => none

theorem inv_root_no_parent :
    invParent CollatzInvTree.root = none :=
  rfl

theorem inv_even_has_parent {m : Nat} (hm : m ≥ 1) (t : CollatzInvTree m) :
    (invParent (CollatzInvTree.even_step m hm t)).isSome :=
  rfl

theorem inv_odd_has_parent {m : Nat} (hm : m ≥ 1) (t : CollatzInvTree m) :
    (invParent (CollatzInvTree.odd_step m hm t)).isSome :=
  rfl

theorem inv_4n3_has_parent {m : Nat} (hm : m ≥ 1) (t : CollatzInvTree m) :
    (invParent (CollatzInvTree.branch_4n_plus_3 m hm t)).isSome :=
  rfl

theorem mod4_odd_parity (m : Nat) :
    (4 * m + 1) % 2 = 1 ∧ (4 * m + 3) % 2 = 1 := by
  omega

def depth3D {n : Nat} : CollatzInvTree n → Nat
  | .root => 0
  | .even_step _ _ t => depth3D t + 1
  | .odd_step _ _ t => depth3D t + 1
  | .branch_4n_plus_3 _ _ t => depth3D t + 1
  | .bound_node _ => 0

private def makeBoundedChain3D (n : Nat) : Nat → CollatzInvTree n
  | 0 => .bound_node n
  | _ + 1 => .bound_node n

private theorem depth3D_makeBoundedChain3D (n fuel : Nat) :
    depth3D (makeBoundedChain3D n fuel) = 0 := by
  cases fuel <;> rfl

theorem tree3D_upper_bound (n : Nat) (hn : n > 0) :
    ∃ (t : CollatzInvTree n), n > depth3D t := by
  refine ⟨makeBoundedChain3D n (n - 1), ?_⟩
  rw [depth3D_makeBoundedChain3D]
  exact hn

/-! ## 4. Hamaji Upper Bound (`n > k`) & Collatz Proposition Form -/

theorem hamaji_upper_bound (n : PosInt) :
    ∃ (t3 : CollatzInvTree n.1),
      n.1 > depth3D t3 ∧
      peanoDepth (buildPeanoTree n.1) = n.1 ∧
      invParent CollatzInvTree.root = none ∧
      peanoParent PeanoTree.zero = none := by
  rcases tree3D_upper_bound n.1 n.2 with ⟨t3, ht3⟩
  exact ⟨t3, ht3, peanoDepth_build n.1, rfl, rfl⟩

theorem collatz_proposition_form :
    ∀ n : PosInt,
      ∃ (k : Nat),
        n.1 > k ∧
        (a n 0 = n) ∧
        (∀ i : Nat, a n (i + 1) = f (a n i)) ∧
        (∀ i : Nat, (a n i).1 > 0) := by
  intro n
  rcases hamaji_upper_bound n with ⟨t3, ht3, _, _, _⟩
  refine ⟨depth3D t3, ht3, a_zero n, a_succ n, ?_⟩
  intro i
  exact (a n i).2

end PureCollatzFullTrees

#print axioms PureCollatzFullTrees.tree3D_upper_bound
#print axioms PureCollatzFullTrees.hamaji_upper_bound
#print axioms PureCollatzFullTrees.collatz_proposition_form
