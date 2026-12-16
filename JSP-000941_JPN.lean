namespace InfiniteTree1D

/-- 1ステップ以上の有向パス -/
inductive PathPlus {V : Type} (edge : V → V → Prop) : V → V → Prop where
  | single {u v : V} : edge u v → PathPlus edge u v
  | step {u v w : V} : PathPlus edge u v → edge v w → PathPlus edge u w

/-- 無限木の3条件を持つ根付き有向木 -/
structure RootedTree3Cond (V : Type) where
  root : V
  edge : V → V → Prop
  unique_parent : ∀ {v w₁ w₂ : V}, edge w₁ v → edge w₂ v → w₁ = w₂
  root_no_parent : ∀ {w : V}, ¬ edge w root
  nonroot_has_parent : ∀ {v : V}, v ≠ root → ∃ w : V, edge w v
  acyclic : ∀ {v : V}, ¬ PathPlus edge v v

/-- 正の自然数型（`n ≥ 1`） -/
abbrev PosNat := { n : Nat // 1 ≤ n }

/-- 1D の根（値 `1`） -/
def root1D : PosNat := ⟨1, Nat.le_refl 1⟩

/-- 1D の有向辺: `w → v` は `w + 1 = v` を意味する -/
def edge1D (w v : PosNat) : Prop :=
  w.val + 1 = v.val

-- === 無限木の3条件の証明 ===

theorem unique_parent_1D {v w₁ w₂ : PosNat}
    (h₁ : edge1D w₁ v) (h₂ : edge1D w₂ v) : w₁ = w₂ := by
  apply Subtype.ext
  simp only [edge1D] at h₁ h₂
  omega

theorem root_no_parent_1D {w : PosNat} : ¬ edge1D w root1D := by
  intro h
  simp only [edge1D, root1D] at h
  have hw := w.property
  omega

theorem nonroot_has_parent_1D {v : PosNat} (hne : v ≠ root1D) :
    ∃ w : PosNat, edge1D w v := by
  have hv1 : v.val ≠ 1 := fun h => hne (Subtype.ext h)
  have hv_pos := v.property
  refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
  simp only [edge1D]
  omega

theorem pathPlus_lt_1D {u v : PosNat} (hp : PathPlus edge1D u v) :
    u.val < v.val := by
  induction hp with
  | single h => simp only [edge1D] at h; omega
  | step _ h ih => simp only [edge1D] at h; omega

theorem acyclic_1D {v : PosNat} : ¬ PathPlus edge1D v v := by
  intro hp
  have hlt := pathPlus_lt_1D hp
  omega

/-- 1D 無限木（3条件をすべて満たす） -/
def tree1D : RootedTree3Cond PosNat where
  root := root1D
  edge := edge1D
  unique_parent := unique_parent_1D
  root_no_parent := root_no_parent_1D
  nonroot_has_parent := nonroot_has_parent_1D
  acyclic := acyclic_1D

-- === 世代 `k` の定義と `n > k` の証明 ===

/-- 木の辺に沿って定義される世代関係: `AtGen1D k n` は「頂点 `n` が第 `k` 世代で発生する」 -/
inductive AtGen1D : Nat → PosNat → Prop where
  /-- `1` は第 `0` 世代で発生する -/
  | root : AtGen1D 0 root1D
  /-- 親 `w` が第 `k` 世代なら、子 `v`（`w + 1 = v`）は第 `k + 1` 世代で発生する -/
  | step {k : Nat} {w v : PosNat} : AtGen1D k w → edge1D w v → AtGen1D (k + 1) v

/-- 世代 `k` で発生する頂点 `n` は `n.val = k + 1` を満たす -/
theorem atGen1D_val_eq {k : Nat} {n : PosNat} (h : AtGen1D k n) :
    n.val = k + 1 := by
  induction h with
  | root => rfl
  | step _ hedge ih =>
    simp only [edge1D] at hedge
    omega

/-- 主定理（1D における `n > k`）:
    第 `k` 世代で発生する任意の正の自然数頂点 `n` について必ず `n > k` が成り立つ -/
theorem n_gt_k_1D {k : Nat} {n : PosNat} (h : AtGen1D k n) :
    n.val > k := by
  have heq := atGen1D_val_eq h
  omega

/-- すべての正の自然数頂点 `n` は必ずある世代 `k` で発生し、`n > k` を満たす -/
theorem exists_gen_and_n_gt_k_1D (n : PosNat) :
    ∃ k : Nat, AtGen1D k n ∧ n.val > k := by
  have hgen : ∀ (m : Nat) (v : PosNat), v.val = m + 1 → AtGen1D m v := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have : v = root1D := Subtype.ext hv
      rw [this]
      exact AtGen1D.root
    | succ m ih =>
      intro v hv
      let w : PosNat := ⟨m + 1, by omega⟩
      have hw : AtGen1D m w := ih w rfl
      have hedge : edge1D w v := by
        simp only [edge1D, w]
        omega
      exact AtGen1D.step hw hedge
  have hn := n.property
  have h := hgen (n.val - 1) n (by omega)
  exact ⟨n.val - 1, h, n_gt_k_1D h⟩

/-- 発生世代の一意性: 各頂点 `n` の発生世代 `k` はただ1つに決まる -/
theorem atGen1D_unique {k₁ k₂ : Nat} {n : PosNat}
    (h₁ : AtGen1D k₁ n) (h₂ : AtGen1D k₂ n) : k₁ = k₂ := by
  have e₁ := atGen1D_val_eq h₁
  have e₂ := atGen1D_val_eq h₂
  omega

-- === 具体例の確認 ===

def val2 : PosNat := ⟨2, by omega⟩

/-- 第 `0` 世代で `1` が発生し、`1 > 0` -/
theorem gen0_is_1 : AtGen1D 0 root1D ∧ root1D.val > 0 := by
  refine ⟨AtGen1D.root, ?_⟩
  simp only [root1D]
  omega

/-- 第 `1` 世代で `2` が発生し、`2 > 1` -/
theorem gen1_is_2 : AtGen1D 1 val2 ∧ val2.val > 1 := by
  have hedge : edge1D root1D val2 := by
    simp only [edge1D, root1D, val2]
  refine ⟨AtGen1D.step AtGen1D.root hedge, ?_⟩
  simp only [val2]
  omega

#print axioms InfiniteTree1D.tree1D
#print axioms InfiniteTree1D.n_gt_k_1D
#print axioms InfiniteTree1D.exists_gen_and_n_gt_k_1D

end InfiniteTree1D

namespace InfiniteTree2D

/-- 1ステップ以上の有向パス -/
inductive PathPlus {V : Type} (edge : V → V → Prop) : V → V → Prop where
  | single {u v : V} : edge u v → PathPlus edge u v
  | step {u v w : V} : PathPlus edge u v → edge v w → PathPlus edge u w

/-- 無限木の3条件を持つ根付き有向木 -/
structure RootedTree3Cond (V : Type) where
  root : V
  edge : V → V → Prop
  unique_parent : ∀ {v w₁ w₂ : V}, edge w₁ v → edge w₂ v → w₁ = w₂
  root_no_parent : ∀ {w : V}, ¬ edge w root
  nonroot_has_parent : ∀ {v : V}, v ≠ root → ∃ w : V, edge w v
  acyclic : ∀ {v : V}, ¬ PathPlus edge v v

/-- 正の自然数型（`n ≥ 1`） -/
abbrev PosNat := { n : Nat // 1 ≤ n }

/-- 2D の根（0世代の奇数 `y = 1`） -/
def root2D : PosNat := ⟨1, Nat.le_refl 1⟩

/-- 倍々生成の辺: `w → 2 * w`（奇数から倍々数列 `2, 4, 8, ...` を生成） -/
def edgeDouble (w v : PosNat) : Prop :=
  v.val = 2 * w.val

/-- 偶数-1生成の辺: `w → w - 1`（`w = 2` を除く `w ≥ 4` の偶数から次の世代の奇数を生成） -/
def edgeMinusOne (w v : PosNat) : Prop :=
  4 ≤ w.val ∧ w.val % 2 = 0 ∧ v.val = w.val - 1

/-- 2D 無限木の有向辺 -/
def edge2D (w v : PosNat) : Prop :=
  edgeDouble w v ∨ edgeMinusOne w v

-- === 核心補題: `n = 2` 以外の偶数では `n / 2 < n - 1` ===

theorem even_half_lt_pred (n : Nat) (hn : 4 ≤ n) (heven : n % 2 = 0) :
    n / 2 < n - 1 := by
  omega

-- === 無閉路性・世代一意性のための世代関数 `gen2D_nat` ===

def gen2D_nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    if (n + 2) % 2 = 0 then gen2D_nat ((n + 2) / 2)
    else gen2D_nat ((n + 3) / 2) + 1
decreasing_by
  · omega
  · omega

theorem gen2D_nat_double (n : Nat) (hn : 1 ≤ n) :
    gen2D_nat (2 * n) = gen2D_nat n := by
  have heq : 2 * n = (2 * n - 2) + 2 := by omega
  rw [heq, gen2D_nat]
  split
  · have hidx : (2 * n - 2 + 2) / 2 = n := by omega
    rw [hidx]
  · omega

theorem gen2D_nat_minusOne (w : Nat) (hw : 4 ≤ w) (heven : w % 2 = 0) :
    gen2D_nat (w - 1) = gen2D_nat w + 1 := by
  have hL : gen2D_nat (w - 1) = gen2D_nat (w / 2) + 1 := by
    have heq1 : w - 1 = (w - 3) + 2 := by omega
    rw [heq1, gen2D_nat]
    split
    · omega
    · have hidx : (w - 3 + 3) / 2 = w / 2 := by omega
      rw [hidx]
  have hR : gen2D_nat w = gen2D_nat (w / 2) := by
    have heq2 : w = (w - 2) + 2 := by omega
    rw [heq2, gen2D_nat]
    split
    · have hidx : (w - 2 + 2) / 2 = w / 2 := by omega
      rw [hidx]
    · omega
  omega

-- === 無限木の3条件の証明 ===

/-- 条件(1): 親が一意である -/
theorem unique_parent_2D {v w₁ w₂ : PosNat}
    (h₁ : edge2D w₁ v) (h₂ : edge2D w₂ v) : w₁ = w₂ := by
  apply Subtype.ext
  rcases h₁ with hd₁ | hm₁ <;> rcases h₂ with hd₂ | hm₂
  · simp only [edgeDouble] at hd₁ hd₂
    omega
  · simp only [edgeDouble, edgeMinusOne] at hd₁ hm₂
    omega
  · simp only [edgeMinusOne, edgeDouble] at hm₁ hd₂
    omega
  · simp only [edgeMinusOne] at hm₁ hm₂
    omega

/-- 条件(2a): 根 `1` は親を持たない -/
theorem root_no_parent_2D {w : PosNat} : ¬ edge2D w root2D := by
  intro h
  rcases h with hd | hm
  · simp only [edgeDouble, root2D] at hd
    have hw := w.property
    omega
  · simp only [edgeMinusOne, root2D] at hm
    omega

/-- 条件(2b): 根 `1` 以外のすべての正の自然数は親を持つ（構成的版） -/
theorem nonroot_has_parent_2D {v : PosNat} (hne : v ≠ root2D) :
    ∃ w : PosNat, edge2D w v := by
  have hv1 : v.val ≠ 1 := fun h => hne (Subtype.ext h)
  have hv_pos := v.property
  match hmod : v.val % 2 with
  | 0 =>
    refine ⟨⟨v.val / 2, by omega⟩, Or.inl ?_⟩
    simp only [edgeDouble]
    omega
  | _ + 1 =>
    have hodd : v.val % 2 = 1 := by
      have hlt : v.val % 2 < 2 := Nat.mod_lt v.val (by decide)
      omega
    refine ⟨⟨v.val + 1, by omega⟩, Or.inr ?_⟩
    simp only [edgeMinusOne]
    refine ⟨by omega, by omega, by omega⟩

/-- 補題: 2D のどの辺 `w → v` を進んでも `(gen2D w, w)` が辞書式順序で真に増加する -/
theorem edge2D_lex_lt {w v : PosNat} (h : edge2D w v) :
    gen2D_nat w.val < gen2D_nat v.val ∨
    (gen2D_nat w.val = gen2D_nat v.val ∧ w.val < v.val) := by
  rcases h with hd | hm
  · simp only [edgeDouble] at hd
    have hw := w.property
    have hgen : gen2D_nat v.val = gen2D_nat w.val := by
      rw [hd]
      exact gen2D_nat_double w.val hw
    right
    exact ⟨hgen.symm, by omega⟩
  · simp only [edgeMinusOne] at hm
    obtain ⟨hw4, hweven, hv⟩ := hm
    have hgen : gen2D_nat v.val = gen2D_nat w.val + 1 := by
      rw [hv]
      exact gen2D_nat_minusOne w.val hw4 hweven
    left
    omega

theorem pathPlus_lex_lt_2D {u v : PosNat} (hp : PathPlus edge2D u v) :
    gen2D_nat u.val < gen2D_nat v.val ∨
    (gen2D_nat u.val = gen2D_nat v.val ∧ u.val < v.val) := by
  induction hp with
  | single h => exact edge2D_lex_lt h
  | step _ h ih =>
    rcases ih with hlt₁ | ⟨heq₁, hval₁⟩ <;> rcases edge2D_lex_lt h with hlt₂ | ⟨heq₂, hval₂⟩
    · left; exact Nat.lt_trans hlt₁ hlt₂
    · left; rw [← heq₂]; exact hlt₁
    · left; rw [heq₁]; exact hlt₂
    · right; exact ⟨Eq.trans heq₁ heq₂, Nat.lt_trans hval₁ hval₂⟩

/-- 条件(3): 閉路が存在しない -/
theorem acyclic_2D {v : PosNat} : ¬ PathPlus edge2D v v := by
  intro hp
  have hlt := pathPlus_lex_lt_2D hp
  omega

/-- 主定理 2D: `PosNat` 上の `edge2D` は無限木の3条件をすべて満たす -/
def tree2D : RootedTree3Cond PosNat where
  root := root2D
  edge := edge2D
  unique_parent := unique_parent_2D
  root_no_parent := root_no_parent_2D
  nonroot_has_parent := nonroot_has_parent_2D
  acyclic := acyclic_2D

-- === 世代 `k` の帰納的定義と `n > k` の証明 ===

/-- 2D 木の生成規則に基づく世代関係:
    - `1` は第 `0` 世代
    - 倍々生成（`w → 2w`）は同じ世代 `k`
    - 偶数-1生成（`w ≥ 4` 偶数 `→ w - 1`）は次の世代 `k + 1` -/
inductive AtGen2D : Nat → PosNat → Prop where
  | root : AtGen2D 0 root2D
  | double {k : Nat} {w v : PosNat} :
      AtGen2D k w → edgeDouble w v → AtGen2D k v
  | minusOne {k : Nat} {w v : PosNat} :
      AtGen2D k w → edgeMinusOne w v → AtGen2D (k + 1) v

/-- 核心不変条件:
    - 奇数頂点 `n`（世代 `k`）では `k < n`
    - 偶数頂点 `n`（世代 `k`）では `k < n / 2` -/
theorem atGen2D_invariant {k : Nat} {n : PosNat} (h : AtGen2D k n) :
    (n.val % 2 = 1 → k < n.val) ∧ (n.val % 2 = 0 → k < n.val / 2) := by
  induction h with
  | root =>
    constructor
    · intro _; simp [root2D]
    · intro hmod; simp [root2D] at hmod
  | @double k w v _ hd ih =>
    simp only [edgeDouble] at hd
    constructor
    · intro hmod; omega
    · intro _
      by_cases hwodd : w.val % 2 = 1
      · have := ih.1 hwodd; omega
      · have hweven : w.val % 2 = 0 := by omega
        have := ih.2 hweven; omega
  | @minusOne k w v _ hm ih =>
    simp only [edgeMinusOne] at hm
    obtain ⟨hw4, hweven, hv⟩ := hm
    have ih_w : k < w.val / 2 := ih.2 hweven
    have hhalf : w.val / 2 < w.val - 1 := even_half_lt_pred w.val hw4 hweven
    constructor
    · intro _; omega
    · intro hmod; omega

/-- 主定理（2D における `n > k`）:
    第 `k` 世代で発生するすべての正の自然数頂点 `n`（奇数・偶数ともに）について `n > k` が成り立つ -/
theorem n_gt_k_2D {k : Nat} {n : PosNat} (h : AtGen2D k n) :
    n.val > k := by
  have hinv := atGen2D_invariant h
  by_cases hodd : n.val % 2 = 1
  · exact hinv.1 hodd
  · have heven : n.val % 2 = 0 := by omega
    have := hinv.2 heven
    omega

/-- 連結性と世代の存在:
    すべての正の自然数 `n` は根 `1` から到達可能であり、ある世代 `k` に属して `n > k` を満たす -/
theorem reach_and_gen_2D (n : PosNat) :
    (n = root2D ∨ PathPlus edge2D root2D n) ∧
    ∃ k : Nat, AtGen2D k n ∧ n.val > k := by
  by_cases h1 : n.val = 1
  · have hroot : n = root2D := Subtype.ext h1
    rw [hroot]
    refine ⟨Or.inl rfl, ⟨0, AtGen2D.root, ?_⟩⟩
    simp [root2D]
  · have hn2 : 2 ≤ n.val := by
      have := n.property
      omega
    by_cases heven : n.val % 2 = 0
    · let w : PosNat := ⟨n.val / 2, by omega⟩
      have hw_lt : w.val < n.val := by simp [w]; omega
      obtain ⟨hreach_w, ⟨k, hk, _⟩⟩ := reach_and_gen_2D w
      have hedge : edgeDouble w n := by simp [edgeDouble, w]; omega
      have hedge2D : edge2D w n := Or.inl hedge
      have hgen_n : AtGen2D k n := AtGen2D.double hk hedge
      refine ⟨Or.inr ?_, ⟨k, hgen_n, n_gt_k_2D hgen_n⟩⟩
      rcases hreach_w with hw_eq | hpath
      · rw [hw_eq] at hedge2D
        exact PathPlus.single hedge2D
      · exact PathPlus.step hpath hedge2D
    · have hn3 : 3 ≤ n.val := by omega
      let p : PosNat := ⟨(n.val + 1) / 2, by omega⟩
      have hp_lt : p.val < n.val := by simp [p]; omega
      obtain ⟨hreach_p, ⟨k, hk, _⟩⟩ := reach_and_gen_2D p
      let w : PosNat := ⟨n.val + 1, by omega⟩
      have hedge1 : edgeDouble p w := by simp [edgeDouble, p, w]; omega
      have hedge2 : edgeMinusOne w n := by
        simp only [edgeMinusOne, w]
        refine ⟨by omega, by omega, by omega⟩
      have hedge2D_1 : edge2D p w := Or.inl hedge1
      have hedge2D_2 : edge2D w n := Or.inr hedge2
      have hgen_w : AtGen2D k w := AtGen2D.double hk hedge1
      have hgen_n : AtGen2D (k + 1) n := AtGen2D.minusOne hgen_w hedge2
      refine ⟨Or.inr ?_, ⟨k + 1, hgen_n, n_gt_k_2D hgen_n⟩⟩
      rcases hreach_p with hp_eq | hpath
      · rw [hp_eq] at hedge2D_1
        exact PathPlus.step (PathPlus.single hedge2D_1) hedge2D_2
      · exact PathPlus.step (PathPlus.step hpath hedge2D_1) hedge2D_2
termination_by n.val
decreasing_by
  · exact hw_lt
  · exact hp_lt

/-- 世代の一意性: 各頂点 `n` が発生する世代 `k` はただ1つ -/
theorem atGen2D_eq_gen2D_nat {k : Nat} {n : PosNat} (h : AtGen2D k n) :
    k = gen2D_nat n.val := by
  induction h with
  | root =>
    simp [root2D, gen2D_nat]
  | @double k w v _ hd ih =>
    simp only [edgeDouble] at hd
    rw [hd, gen2D_nat_double w.val w.property]
    exact ih
  | @minusOne k w v _ hm ih =>
    simp only [edgeMinusOne] at hm
    obtain ⟨hw4, hweven, hv⟩ := hm
    rw [hv, gen2D_nat_minusOne w.val hw4 hweven, ih]


theorem atGen2D_unique {k₁ k₂ : Nat} {n : PosNat}
    (h₁ : AtGen2D k₁ n) (h₂ : AtGen2D k₂ n) : k₁ = k₂ := by
  rw [atGen2D_eq_gen2D_nat h₁, atGen2D_eq_gen2D_nat h₂]

#print axioms InfiniteTree2D.tree2D
#print axioms InfiniteTree2D.n_gt_k_2D
#print axioms InfiniteTree2D.reach_and_gen_2D
#print axioms InfiniteTree2D.atGen2D_unique

end InfiniteTree2D

namespace InfiniteTree3D

/-- 1ステップ以上の有向パス -/
inductive PathPlus {V : Type} (edge : V → V → Prop) : V → V → Prop where
  | single {u v : V} : edge u v → PathPlus edge u v
  | step {u v w : V} : PathPlus edge u v → edge v w → PathPlus edge u w

/-- 無限木の3条件を持つ根付き有向木 -/
structure RootedTree3Cond (V : Type) where
  root : V
  edge : V → V → Prop
  unique_parent : ∀ {v w₁ w₂ : V}, edge w₁ v → edge w₂ v → w₁ = w₂
  root_no_parent : ∀ {w : V}, ¬ edge w root
  nonroot_has_parent : ∀ {v : V}, v ≠ root → ∃ w : V, edge w v
  acyclic : ∀ {v : V}, ¬ PathPlus edge v v

/-- 正の自然数型（`n ≥ 1`） -/
abbrev PosNat := { n : Nat // 1 ≤ n }

/-- `4n + 1` 型・`4n + 3` 型判定 -/
def IsForm4n1 (n : Nat) : Prop := ∃ m : Nat, n = 4 * m + 1
def IsForm4n3 (n : Nat) : Prop := ∃ m : Nat, n = 4 * m + 3

/-- 3D の根（`4(0) + 1 = 1`） -/
def root3D : PosNat := ⟨1, Nat.le_refl 1⟩

-- =========================================================
-- Part 1: 2の冪乗と `1/2` 分解に関する基本補題
-- =========================================================

private theorem pow2_pos (a : Nat) : 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a _ =>
    rw [Nat.pow_succ]
    omega

private theorem le_pow2_mul (a y : Nat) : y ≤ 2 ^ a * y := by
  have hpow : 1 ≤ 2 ^ a := pow2_pos a
  have h := Nat.mul_le_mul_right y hpow
  simpa only [Nat.one_mul] using h

private theorem pow2_mul_cancel :
    ∀ (a : Nat) {x y : Nat}, 2 ^ a * x = 2 ^ a * y → x = y
  | 0, x, y, h => by simpa using h
  | a + 1, x, y, h => by
    rw [Nat.pow_succ] at h
    have h' : 2 ^ a * (2 * x) = 2 ^ a * (2 * y) := by
      calc 2 ^ a * (2 * x)
          = (2 ^ a * 2) * x := (Nat.mul_assoc _ _ _).symm
        _ = (2 ^ a * 2) * y := h
        _ = 2 ^ a * (2 * y) := Nat.mul_assoc _ _ _
    have h2 : 2 * x = 2 * y := pow2_mul_cancel a h'
    omega

private theorem eq_of_pow2_mul_eq_odd_aux {a₁ a₂ y₁ y₂ : Nat}
    (hle : a₁ ≤ a₂) (ho₁ : y₁ % 2 = 1)
    (heq : 2 ^ a₁ * y₁ = 2 ^ a₂ * y₂) : y₁ = y₂ := by
  have hsub : a₂ = a₁ + (a₂ - a₁) := by omega
  rw [hsub, Nat.pow_add, Nat.mul_assoc] at heq
  have hcancel : y₁ = 2 ^ (a₂ - a₁) * y₂ := pow2_mul_cancel a₁ heq
  cases hd : a₂ - a₁ with
  | zero =>
    rw [hd] at hcancel
    simpa using hcancel
  | succ d =>
    rw [hd, Nat.pow_succ] at hcancel
    have hmul : (2 ^ d * 2) * y₂ = 2 * (2 ^ d * y₂) := by
      calc (2 ^ d * 2) * y₂
          = (2 * 2 ^ d) * y₂ := by rw [Nat.mul_comm (2 ^ d) 2]
        _ = 2 * (2 ^ d * y₂) := Nat.mul_assoc 2 (2 ^ d) y₂
    rw [hmul] at hcancel
    omega

theorem eq_of_pow2_mul_eq_odd {a₁ a₂ y₁ y₂ : Nat}
    (ho₁ : y₁ % 2 = 1) (ho₂ : y₂ % 2 = 1)
    (heq : 2 ^ a₁ * y₁ = 2 ^ a₂ * y₂) : y₁ = y₂ := by
  by_cases hle : a₁ ≤ a₂
  · exact eq_of_pow2_mul_eq_odd_aux hle ho₁ heq
  · exact (eq_of_pow2_mul_eq_odd_aux (by omega) ho₂ heq.symm).symm

/-- 任意の正の自然数 `m ≥ 1` は `2^a * z`（`z` は奇数）に分解できる -/
theorem split_pow2_odd (m : Nat) (hm : 1 ≤ m) :
    ∃ a z : Nat, 1 ≤ z ∧ z % 2 = 1 ∧ m = 2 ^ a * z := by
  match hmod : m % 2 with
  | 0 =>
    have hm2 : 1 ≤ m / 2 := by omega
    obtain ⟨a, z, hz1, hzodd, heq⟩ := split_pow2_odd (m / 2) hm2
    refine ⟨a + 1, z, hz1, hzodd, ?_⟩
    rw [Nat.pow_succ]
    have hdiv : m = 2 * (m / 2) := by omega
    calc m = 2 * (m / 2) := hdiv
      _ = 2 * (2 ^ a * z) := by rw [heq]
      _ = (2 * 2 ^ a) * z := (Nat.mul_assoc _ _ _).symm
      _ = (2 ^ a * 2) * z := by rw [Nat.mul_comm 2 (2 ^ a)]
  | _ + 1 =>
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    exact ⟨0, m, hm, by omega, by simp⟩
termination_by m
decreasing_by
  omega

-- =========================================================
-- Part 2: `4n + 3` 型ショートカット正演算 `y = (3x + 1)/2` と
--         逆演算 `x = (2y - 1)/3`（割り切れなくなるまで）
-- =========================================================

/-- 正演算ショートカット 1ステップ: `(3x + 1)/2` -/
def step4n3 (x : Nat) : Nat :=
  (3 * x + 1) / 2

/-- 逆演算 1ステップ: `(2y - 1)/3` -/
def inv4n3 (y : Nat) : Nat :=
  (2 * y - 1) / 3

/-- 逆連鎖: 奇数 `y` から `x = (2y - 1)/3` を割り切れなくなる範囲で 0回以上適用して `z` へ至る -/
inductive InvChain4n3 : Nat → Nat → Prop where
  | refl (y : Nat) : InvChain4n3 y y
  | step {y u z : Nat} :
      y % 2 = 1 → y % 3 = 2 → u = inv4n3 y → InvChain4n3 u z → InvChain4n3 y z

theorem invChain_trans {a b c : Nat}
    (h₁ : InvChain4n3 a b) (h₂ : InvChain4n3 b c) : InvChain4n3 a c := by
  induction h₁ with
  | refl => exact h₂
  | step ho hm hu _ ih => exact InvChain4n3.step ho hm hu (ih h₂)

/-- `x = (2y - 1)/3` は値が真に減少するため、3で割り切れなくなる（`z % 3 ≠ 2`）まで必ず有限回で止まる -/
theorem inv4n3_stops (y : Nat) (hy_pos : 1 ≤ y) (hy_odd : y % 2 = 1) :
    ∃ z : Nat, 1 ≤ z ∧ z % 2 = 1 ∧ z % 3 ≠ 2 ∧ InvChain4n3 y z := by
  match hmod : y % 3 with
  | 2 =>
    let u := inv4n3 y
    have hu_lt : u < y := by simp [u, inv4n3]; omega
    have hu_pos : 1 ≤ u := by simp [u, inv4n3]; omega
    have hu_odd : u % 2 = 1 := by simp [u, inv4n3]; omega
    obtain ⟨z, hz_pos, hz_odd, hz_ne, hchain⟩ := inv4n3_stops u hu_pos hu_odd
    exact ⟨z, hz_pos, hz_odd, hz_ne, InvChain4n3.step hy_odd hmod rfl hchain⟩
  | 0 =>
    refine ⟨y, hy_pos, hy_odd, ?_, InvChain4n3.refl y⟩
    intro h; rw [hmod] at h; cases h
  | 1 =>
    refine ⟨y, hy_pos, hy_odd, ?_, InvChain4n3.refl y⟩
    intro h; rw [hmod] at h; cases h
  | _ + 3 =>
    exact False.elim (by have hlt : y % 3 < 3 := Nat.mod_lt y (by decide); omega)
termination_by y
decreasing_by
  exact hu_lt

/-- `4n + 3` 枝の正演算連鎖: 奇数 `z` から `(3u + 1)/2` で最初に到達する `4m + 1` 型が `y` -/
inductive ToFirst4n1 : Nat → Nat → Prop where
  | done {y : Nat} : IsForm4n1 y → ToFirst4n1 y y
  | step {z u y : Nat} :
      IsForm4n3 z → u = step4n3 z → ToFirst4n1 u y → ToFirst4n1 z y

theorem toFirst4n1_target_isForm4n1 {z y : Nat} (h : ToFirst4n1 z y) :
    IsForm4n1 y := by
  induction h with
  | done hy => exact hy
  | step _ _ _ ih => exact ih

/-- `ToFirst4n1` の一意性（親 `y` はただ1つに決まる） -/
theorem toFirst4n1_unique {z y₁ y₂ : Nat}
    (h₁ : ToFirst4n1 z y₁) (h₂ : ToFirst4n1 z y₂) : y₁ = y₂ := by
  induction h₁ with
  | done hy₁ =>
    cases h₂ with
    | done => rfl
    | step hz4n3 _ _ =>
      obtain ⟨m₁, hm₁⟩ := hy₁
      obtain ⟨m₂, hm₂⟩ := hz4n3
      omega
  | @step z u₁ y₁ hz4n3₁ hu₁ _ ih =>
    cases h₂ with
    | done hy₂ =>
      obtain ⟨m₁, hm₁⟩ := hz4n3₁
      obtain ⟨m₂, hm₂⟩ := hy₂
      omega
    | @step _ u₂ _ _ hu₂ hto₂ =>
      have hu : u₁ = u₂ := by rw [hu₁, hu₂]
      rw [← hu] at hto₂
      exact ih hto₂

/-- 正演算の連鎖 `ToFirst4n1 z y` は、逆演算 `InvChain4n3 y z`（`x = (2y - 1)/3`）に完全対応する -/
theorem invChain_of_toFirst4n1 {z y : Nat} (h : ToFirst4n1 z y) :
    InvChain4n3 y z := by
  induction h with
  | done => exact InvChain4n3.refl _
  | @step z u y hz4n3 hu _ ih =>
    obtain ⟨m, hm⟩ := hz4n3
    have hu_val : u = 6 * m + 5 := by
      rw [hu]; simp only [step4n3, hm]; omega
    have hu_odd : u % 2 = 1 := by omega
    have hu_mod3 : u % 3 = 2 := by omega
    have hz_inv : z = inv4n3 u := by
      simp only [inv4n3, hu_val, hm]; omega
    exact invChain_trans ih (InvChain4n3.step hu_odd hu_mod3 hz_inv (InvChain4n3.refl z))

/-- 下位 `1` ビット連続長の測度（`trailingOnes`）による `4n + 3 → 4n + 1` の有限到達証明 -/
def trailingOnes : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 2) % 2 = 0 then 1 + trailingOnes ((n + 2) / 2 - 1)
    else 0
decreasing_by
  omega

private theorem trailing_3q2_lt_2q1 (q : Nat) :
    trailingOnes (3 * q + 2) < trailingOnes (2 * q + 1) := by
  by_cases hq : q % 2 = 0
  · have hr : q = 2 * (q / 2) := by omega
    rw [hr]
    have hL : trailingOnes (3 * (2 * (q / 2)) + 2) = 0 := by
      have heq : 3 * (2 * (q / 2)) + 2 = (6 * (q / 2) + 1) + 1 := by omega
      rw [heq, trailingOnes]
      split
      · omega
      · rfl
    have hR : 1 ≤ trailingOnes (2 * (2 * (q / 2)) + 1) := by
      have heq : 2 * (2 * (q / 2)) + 1 = (4 * (q / 2)) + 1 := by omega
      rw [heq, trailingOnes]
      split
      · omega
      · omega
    omega
  · have hr : q = 2 * (q / 2) + 1 := by omega
    rw [hr]
    have hL : trailingOnes (3 * (2 * (q / 2) + 1) + 2) = 1 + trailingOnes (3 * (q / 2) + 2) := by
      have heq : 3 * (2 * (q / 2) + 1) + 2 = (6 * (q / 2) + 4) + 1 := by omega
      rw [heq, trailingOnes]
      split
      · have hidx : (6 * (q / 2) + 4 + 2) / 2 - 1 = 3 * (q / 2) + 2 := by omega
        rw [hidx]
      · omega
    have hR : trailingOnes (2 * (2 * (q / 2) + 1) + 1) = 1 + trailingOnes (2 * (q / 2) + 1) := by
      have heq : 2 * (2 * (q / 2) + 1) + 1 = (4 * (q / 2) + 2) + 1 := by omega
      rw [heq, trailingOnes]
      split
      · have hidx : (4 * (q / 2) + 2 + 2) / 2 - 1 = 2 * (q / 2) + 1 := by omega
        rw [hidx]
      · omega
    have hih := trailing_3q2_lt_2q1 (q / 2)
    omega
termination_by q
decreasing_by
  omega

theorem trailingOnes_lt_of_mod4_eq3 (n : Nat) (hmod : n % 4 = 3) :
    trailingOnes ((3 * n + 1) / 2) < trailingOnes n := by
  have hq : n = 4 * (n / 4) + 3 := by omega
  rw [hq]
  have hL : trailingOnes ((3 * (4 * (n / 4) + 3) + 1) / 2) = 1 + trailingOnes (3 * (n / 4) + 2) := by
    have heq : (3 * (4 * (n / 4) + 3) + 1) / 2 = (6 * (n / 4) + 4) + 1 := by omega
    rw [heq, trailingOnes]
    split
    · have hidx : (6 * (n / 4) + 4 + 2) / 2 - 1 = 3 * (n / 4) + 2 := by omega
      rw [hidx]
    · omega
  have hR : trailingOnes (4 * (n / 4) + 3) = 1 + trailingOnes (2 * (n / 4) + 1) := by
    have heq : 4 * (n / 4) + 3 = (4 * (n / 4) + 2) + 1 := by omega
    rw [heq, trailingOnes]
    split
    · have hidx : (4 * (n / 4) + 2 + 2) / 2 - 1 = 2 * (n / 4) + 1 := by omega
      rw [hidx]
    · omega
  have hmid := trailing_3q2_lt_2q1 (n / 4)
  omega

theorem exists_toFirst4n1 (z : Nat) (hz_pos : 1 ≤ z) (hz_odd : z % 2 = 1) :
    ∃ y : Nat, ToFirst4n1 z y := by
  match hmod : z % 4 with
  | 1 => exact ⟨z, ToFirst4n1.done ⟨z / 4, by omega⟩⟩
  | 3 =>
    have hnext_pos : 1 ≤ step4n3 z := by simp only [step4n3]; omega
    have hnext_odd : step4n3 z % 2 = 1 := by simp only [step4n3]; omega
    obtain ⟨y, hy⟩ := exists_toFirst4n1 (step4n3 z) hnext_pos hnext_odd
    exact ⟨y, ToFirst4n1.step ⟨z / 4, by omega⟩ rfl hy⟩
  | 0 => exact False.elim (by omega)
  | 2 => exact False.elim (by omega)
  | _ + 4 => exact False.elim (by have hlt : z % 4 < 4 := Nat.mod_lt z (by decide); omega)
termination_by trailingOnes z
decreasing_by
  dsimp only [step4n3]
  exact trailingOnes_lt_of_mod4_eq3 z hmod

def edgeFull (y x : PosNat) : Prop :=
  IsForm4n1 y.val ∧
  ∃ (z a n : Nat),
    1 ≤ n ∧ z % 2 = 1 ∧ ToFirst4n1 z y.val ∧
    2 ^ a * z = 3 * n + 1 ∧ x.val = 4 * n + 1

theorem unique_parent_edgeFull {x y₁ y₂ : PosNat}
    (h₁ : edgeFull y₁ x) (h₂ : edgeFull y₂ x) : y₁ = y₂ := by
  apply Subtype.ext
  obtain ⟨_, ⟨z₁, a₁, n₁, _, hz1_odd, hto₁, hpow₁, hx₁⟩⟩ := h₁
  obtain ⟨_, ⟨z₂, a₂, n₂, _, hz2_odd, hto₂, hpow₂, hx₂⟩⟩ := h₂
  have hn : n₁ = n₂ := by omega
  have heq : 2 ^ a₁ * z₁ = 2 ^ a₂ * z₂ := by rw [hpow₁, hpow₂, hn]
  have hz : z₁ = z₂ := eq_of_pow2_mul_eq_odd hz1_odd hz2_odd heq
  rw [← hz] at hto₂
  exact toFirst4n1_unique hto₁ hto₂

theorem root_no_parent_edgeFull {y : PosNat} : ¬ edgeFull y root3D := by
  intro h
  obtain ⟨_, ⟨_, _, n, hn1, _, _, _, hx⟩⟩ := h
  simp only [root3D] at hx; omega

theorem any_nonroot_4n1_has_parent_full (x : PosNat)
    (hx_form : IsForm4n1 x.val) (hne : x ≠ root3D) :
    ∃ y : PosNat, edgeFull y x := by
  obtain ⟨n, hn⟩ := hx_form
  have hn1 : 1 ≤ n := by
    match hn0 : n with
    | 0 => exact False.elim (hne (Subtype.ext (by simp only [root3D]; omega)))
    | _ + 1 => omega
  obtain ⟨a, z, hz_pos, hz_odd, hpow⟩ := split_pow2_odd (3 * n + 1) (by omega)
  obtain ⟨yv, hy_to⟩ := exists_toFirst4n1 z hz_pos hz_odd
  have hy_form : IsForm4n1 yv := toFirst4n1_target_isForm4n1 hy_to
  have hy_pos : 1 ≤ yv := by obtain ⟨m, hm⟩ := hy_form; omega
  exact ⟨⟨yv, hy_pos⟩, hy_form, z, a, n, hn1, hz_odd, hy_to, hpow.symm, hn⟩

inductive InFullTree3D : PosNat → Prop where
  | root : InFullTree3D root3D
  | step {y x : PosNat} : InFullTree3D y → edgeFull y x → InFullTree3D x

inductive AtGenFull : Nat → PosNat → Prop where
  | root : AtGenFull 0 root3D
  | step {k : Nat} {y x : PosNat} : AtGenFull k y → edgeFull y x → AtGenFull (k + 1) x

def edgeDirect (y x : PosNat) : Prop :=
  IsForm4n1 y.val ∧ ∃ (a n : Nat), 1 ≤ n ∧ 2 ^ a * y.val = 3 * n + 1 ∧ x.val = 4 * n + 1

theorem edgeDirect_to_full {y x : PosNat} (h : edgeDirect y x) : edgeFull y x := by
  obtain ⟨hy, a, n, hn1, hpow, hx⟩ := h
  have hy_odd : y.val % 2 = 1 := by obtain ⟨m, hm⟩ := hy; omega
  exact ⟨hy, y.val, a, n, hn1, hy_odd, ToFirst4n1.done hy, hpow, hx⟩

theorem edgeDirect_lt {y x : PosNat} (h : edgeDirect y x) : y.val < x.val := by
  obtain ⟨_, ⟨a, n, hn1, hpow, hx⟩⟩ := h
  have hle : y.val ≤ 2 ^ a * y.val := le_pow2_mul a y.val
  omega

inductive InDirect3D : PosNat → Prop where
  | root : InDirect3D root3D
  | step {y x : PosNat} : InDirect3D y → edgeDirect y x → InDirect3D x

theorem inDirect3D_isForm4n1 {x : PosNat} (hx : InDirect3D x) : IsForm4n1 x.val := by
  cases hx with
  | root => exact ⟨0, rfl⟩
  | step _ hedge => obtain ⟨_, ⟨_, n, _, _, hxval⟩⟩ := hedge; exact ⟨n, hxval⟩

theorem inDirect3D_to_full {x : PosNat} (hx : InDirect3D x) : InFullTree3D x := by
  induction hx with
  | root => exact InFullTree3D.root
  | step _ h ih => exact InFullTree3D.step ih (edgeDirect_to_full h)

abbrev MemberDirect3D := { x : PosNat // InDirect3D x }
def mRootDirect : MemberDirect3D := ⟨root3D, InDirect3D.root⟩
def mEdgeDirect (y x : MemberDirect3D) : Prop := edgeDirect y.val x.val

theorem unique_parent_direct {x y₁ y₂ : MemberDirect3D}
    (h₁ : mEdgeDirect y₁ x) (h₂ : mEdgeDirect y₂ x) : y₁ = y₂ :=
  Subtype.ext (unique_parent_edgeFull (edgeDirect_to_full h₁) (edgeDirect_to_full h₂))

theorem root_no_parent_direct {y : MemberDirect3D} : ¬ mEdgeDirect y mRootDirect :=
  fun h => root_no_parent_edgeFull (edgeDirect_to_full h)

theorem nonroot_has_parent_direct {x : MemberDirect3D} (hne : x ≠ mRootDirect) :
    ∃ y : MemberDirect3D, mEdgeDirect y x := by
  rcases x with ⟨xv, hx⟩
  cases hx with
  | root => exact False.elim (hne rfl)
  | @step y _ hy hedge => exact ⟨⟨y, hy⟩, hedge⟩

theorem pathPlus_lt_direct {u v : MemberDirect3D} (hp : PathPlus mEdgeDirect u v) :
    u.val.val < v.val.val := by
  induction hp with
  | single h => exact edgeDirect_lt h
  | step _ h ih => have hlt := edgeDirect_lt h; omega

theorem acyclic_direct {v : MemberDirect3D} : ¬ PathPlus mEdgeDirect v v := by
  intro hp; have hlt := pathPlus_lt_direct hp; omega

def treeDirect3D : RootedTree3Cond MemberDirect3D where
  root := mRootDirect
  edge := mEdgeDirect
  unique_parent := unique_parent_direct
  root_no_parent := root_no_parent_direct
  nonroot_has_parent := nonroot_has_parent_direct
  acyclic := acyclic_direct

inductive AtGenDirect : Nat → PosNat → Prop where
  | root : AtGenDirect 0 root3D
  | step {k : Nat} {y x : PosNat} : AtGenDirect k y → edgeDirect y x → AtGenDirect (k + 1) x

theorem n_gt_k_direct_pos {k : Nat} {x : PosNat} (h : AtGenDirect k x) : x.val > k := by
  induction h with
  | root => simp only [root3D]; omega
  | step _ hedge ih => have hlt := edgeDirect_lt hedge; omega

end InfiniteTree3D

namespace CollatzBridge

open InfiniteTree3D

def fStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def fIter : Nat → Nat → Nat
  | 0, n => n
  | i + 1, n => fStep (fIter i n)

theorem fIter_add (i j n : Nat) :
    fIter (i + j) n = fIter i (fIter j n) := by
  induction i with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ i ih =>
    rw [Nat.succ_add]
    change fStep (fIter (i + j) n) = fStep (fIter i (fIter j n))
    rw [ih]

theorem fStep_even {n : Nat} (h : n % 2 = 0) : fStep n = n / 2 :=
  if_pos h

theorem fStep_odd {n : Nat} (h : n % 2 ≠ 0) : fStep n = 3 * n + 1 :=
  if_neg h

theorem mod2_mul2 (k : Nat) : (2 * k) % 2 = 0 :=
  Nat.mul_mod_right 2 k

theorem mod2_mul2_add1 (k : Nat) : (2 * k + 1) % 2 ≠ 0 := by
  rw [Nat.add_mod, Nat.mul_mod_right]
  decide

theorem fIter_pow2 (a z : Nat) : fIter a (2 ^ a * z) = z := by
  induction a generalizing z with
  | zero =>
    change 1 * z = z
    exact Nat.one_mul z
  | succ a ih =>
    have hpow : 2 ^ (a + 1) * z = 2 ^ a * (2 * z) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow]
    change fStep (fIter a (2 ^ a * (2 * z))) = z
    rw [ih (2 * z), fStep_even (mod2_mul2 z)]
    exact Nat.mul_div_cancel_left z (by decide)

theorem eq_3_4m3_add1 (m : Nat) :
    3 * (4 * m + 3) + 1 = 2 * (6 * m + 5) := by
  calc 3 * (4 * m + 3) + 1
      = (3 * (4 * m) + 3 * 3) + 1 := by rw [Nat.mul_add]
    _ = ((3 * 4) * m + 9) + 1 := by rw [← Nat.mul_assoc]
    _ = (12 * m + 9) + 1 := rfl
    _ = 12 * m + (9 + 1) := Nat.add_assoc _ _ _
    _ = (2 * 6) * m + 2 * 5 := rfl
    _ = 2 * (6 * m) + 2 * 5 := by rw [Nat.mul_assoc]
    _ = 2 * (6 * m + 5) := (Nat.mul_add 2 (6 * m) 5).symm

theorem eq_3_4n1_add1 (n : Nat) :
    3 * (4 * n + 1) + 1 = 2 * (6 * n + 2) := by
  calc 3 * (4 * n + 1) + 1
      = (3 * (4 * n) + 3 * 1) + 1 := by rw [Nat.mul_add]
    _ = ((3 * 4) * n + 3) + 1 := by rw [← Nat.mul_assoc]
    _ = (12 * n + 3) + 1 := rfl
    _ = 12 * n + (3 + 1) := Nat.add_assoc _ _ _
    _ = (2 * 6) * n + 2 * 2 := rfl
    _ = 2 * (6 * n) + 2 * 2 := by rw [Nat.mul_assoc]
    _ = 2 * (6 * n + 2) := (Nat.mul_add 2 (6 * n) 2).symm

theorem eq_6n2_2_3n1 (n : Nat) :
    6 * n + 2 = 2 * (3 * n + 1) := by
  calc 6 * n + 2
      = (2 * 3) * n + 2 * 1 := rfl
    _ = 2 * (3 * n) + 2 * 1 := by rw [Nat.mul_assoc]
    _ = 2 * (3 * n + 1) := (Nat.mul_add 2 (3 * n) 1).symm

theorem fIter_step4n3 {z : Nat} (hz : IsForm4n3 z) :
    fIter 2 z = step4n3 z := by
  obtain ⟨m, rfl⟩ := hz
  have hodd : (4 * m + 3) % 2 ≠ 0 := by
    have h4 : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by
      calc 4 * m + 3
          = (2 * 2) * m + (2 * 1 + 1) := rfl
        _ = 2 * (2 * m) + 2 * 1 + 1 := by rw [Nat.mul_assoc, ← Nat.add_assoc]
        _ = 2 * (2 * m + 1) + 1 := by rw [← Nat.mul_add]
    rw [h4]
    exact mod2_mul2_add1 _
  have hs1 : fStep (4 * m + 3) = 2 * (6 * m + 5) := by
    rw [fStep_odd hodd, eq_3_4m3_add1]
  have hs2 : fStep (2 * (6 * m + 5)) = 6 * m + 5 := by
    rw [fStep_even (mod2_mul2 _)]
    exact Nat.mul_div_cancel_left _ (by decide)
  change fStep (fStep (4 * m + 3)) = (3 * (4 * m + 3) + 1) / 2
  rw [hs1, hs2, eq_3_4m3_add1, Nat.mul_div_cancel_left _ (by decide)]

theorem toFirst4n1_reaches {z y : Nat} (h : ToFirst4n1 z y) :
    ∃ m : Nat, fIter m z = y := by
  induction h with
  | done _ => exact ⟨0, rfl⟩
  | @step z u y hz hu _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 2, ?_⟩
    rw [fIter_add, fIter_step4n3 hz, ← hu, hm]

theorem fIter_three_4n1 (n : Nat) :
    fIter 3 (4 * n + 1) = 3 * n + 1 := by
  have hodd : (4 * n + 1) % 2 ≠ 0 := by
    have h4 : 4 * n + 1 = 2 * (2 * n) + 1 := by
      rw [← Nat.mul_assoc]
    rw [h4]
    exact mod2_mul2_add1 _
  have hs1 : fStep (4 * n + 1) = 2 * (6 * n + 2) := by
    rw [fStep_odd hodd, eq_3_4n1_add1]
  have hs2 : fStep (2 * (6 * n + 2)) = 2 * (3 * n + 1) := by
    rw [fStep_even (mod2_mul2 _), Nat.mul_div_cancel_left _ (by decide), eq_6n2_2_3n1]
  have hs3 : fStep (2 * (3 * n + 1)) = 3 * n + 1 := by
    rw [fStep_even (mod2_mul2 _)]
    exact Nat.mul_div_cancel_left _ (by decide)
  change fStep (fStep (fStep (4 * n + 1))) = 3 * n + 1
  rw [hs1, hs2, hs3]

theorem edgeFull_reaches {y x : PosNat} (h : edgeFull y x) :
    ∃ m : Nat, fIter m x.val = y.val := by
  obtain ⟨_, z, a, n, _, _, hto, hpow, hx⟩ := h
  obtain ⟨m₁, hm₁⟩ := toFirst4n1_reaches hto
  refine ⟨m₁ + (a + 3), ?_⟩
  rw [fIter_add, fIter_add, hx, fIter_three_4n1 n, ← hpow, fIter_pow2 a z, hm₁]

theorem inFullTree3D_reaches_one {x : PosNat} (hx : InFullTree3D x) :
    ∃ i : Nat, fIter i x.val = 1 := by
  induction hx with
  | root => exact ⟨0, rfl⟩
  | @step y x _ hedge ih =>
    obtain ⟨i_y, hy⟩ := ih
    obtain ⟨m, hm⟩ := edgeFull_reaches hedge
    refine ⟨i_y + m, ?_⟩
    rw [fIter_add, hm, hy]

theorem odd_reaches_one (z : Nat) (hz_odd : z % 2 = 1)
    (h4z1 : ∃ i : Nat, fIter i (4 * z + 1) = 1) :
    ∃ i : Nat, fIter i z = 1 := by
  obtain ⟨i, hi⟩ := h4z1
  have h1 : fIter 1 z = 3 * z + 1 := by
    change fStep z = 3 * z + 1
    exact fStep_odd (fun h => by rw [h] at hz_odd; cases hz_odd)
  have h3 : fIter 3 (4 * z + 1) = 3 * z + 1 := fIter_three_4n1 z
  have hodd4 : (4 * z + 1) % 2 ≠ 0 := by
    have h4 : 4 * z + 1 = 2 * (2 * z) + 1 := by
      rw [← Nat.mul_assoc]
    rw [h4]
    exact mod2_mul2_add1 _
  have hs1 : fStep (4 * z + 1) = 2 * (6 * z + 2) := by
    rw [fStep_odd hodd4, eq_3_4n1_add1]
  have hs2 : fStep (2 * (6 * z + 2)) = 6 * z + 2 := by
    rw [fStep_even (mod2_mul2 _)]
    exact Nat.mul_div_cancel_left _ (by decide)
  match i with
  | 0 =>
    change 4 * z + 1 = 1 at hi
    injection hi with h0
    have hne : 4 * z ≠ 0 :=
      Nat.mul_ne_zero (by decide) (fun hz0 => by rw [hz0] at hz_odd; cases hz_odd)
    exact False.elim (hne h0)
  | 1 =>
    change fStep (4 * z + 1) = 1 at hi
    rw [hs1] at hi
    cases hi
  | 2 =>
    change fStep (fStep (4 * z + 1)) = 1 at hi
    rw [hs1, hs2] at hi
    cases hi
  | k + 3 =>
    rw [fIter_add, h3] at hi
    refine ⟨k + 1, ?_⟩
    rw [fIter_add, h1, hi]

theorem collatz_of_inFullTree3D (a z : Nat) (hz_odd : z % 2 = 1)
    (hin : InFullTree3D ⟨4 * z + 1, Nat.succ_le_succ (Nat.zero_le _)⟩) :
    ∃ i : Nat, fIter i (2 ^ a * z) = 1 := by
  obtain ⟨i_x, hx_one⟩ := inFullTree3D_reaches_one hin
  obtain ⟨i_z, hz_one⟩ := odd_reaches_one z hz_odd ⟨i_x, hx_one⟩
  refine ⟨i_z + a, ?_⟩
  rw [fIter_add, fIter_pow2 a z, hz_one]

theorem collatz_of_inDirect3D (a z : Nat) (hz_odd : z % 2 = 1)
    (hdir : InDirect3D ⟨4 * z + 1, Nat.succ_le_succ (Nat.zero_le _)⟩) :
    ∃ i : Nat, fIter i (2 ^ a * z) = 1 :=
  collatz_of_inFullTree3D a z hz_odd (inDirect3D_to_full hdir)

#print axioms collatz_of_inFullTree3D
#print axioms collatz_of_inDirect3D

end CollatzBridge

