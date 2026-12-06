import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2220_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma evalGates_nil (x : List Bool) : evalGates [] x = x := rfl

lemma evalGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    evalGates (gs1 ++ gs2) x = evalGates gs2 (evalGates gs1 x) := by
  simp [evalGates, List.foldl_append]

lemma evalGates_singleton (g : Gate) (x : List Bool) :
    evalGates [g] x = x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)] := rfl

lemma evalGates_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    evalGates (g :: gs) x =
      evalGates gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalGates]
  | cons g gs ih =>
    rw [evalGates_cons, ih]
    simp
    omega

lemma getD_append_left {α : Type} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {α : Type} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma evalGates_getD_lt (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (evalGates gs x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons]
    have hw' : w < (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]).length := by
      simp; omega
    rw [ih _ hw', getD_append_left _ _ _ _ hw]

lemma evalGates_append_getD_lt (gs1 gs2 : List Gate) (x : List Bool) (w : ℕ)
    (hw : w < x.length + gs1.length) :
    (evalGates (gs1 ++ gs2) x).getD w false = (evalGates gs1 x).getD w false := by
  rw [evalGates_append, evalGates_getD_lt]
  rw [evalGates_length]
  exact hw

def AllMono2 (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma allMono2_nil : AllMono2 [] := by
  intro g hg; cases hg

lemma allMono2_append {gs1 gs2 : List Gate} (h1 : AllMono2 gs1) (h2 : AllMono2 gs2) :
    AllMono2 (gs1 ++ gs2) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h1 g h
  · exact h2 g h

lemma allMono2_cons {g : Gate} {gs : List Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hgs : AllMono2 gs) : AllMono2 (g :: gs) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | h
  · exact hg
  · exact hgs g' h

def ReadsBackFrom (base : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < base + j

lemma readsBackFrom_nil (base : ℕ) : ReadsBackFrom base [] := by
  intro j hj; simp at hj

lemma readsBackFrom_cons {base : ℕ} {g : Gate} {gs : List Gate}
    (hg : ∀ i ∈ g.inputs, i < base)
    (hgs : ReadsBackFrom (base + 1) gs) : ReadsBackFrom base (g :: gs) := by
  intro j hj i hi
  cases j with
  | zero =>
    simpa using hg i hi
  | succ j' =>
    have hj' : j' < gs.length := by simpa using hj
    have h := hgs j' hj' i (by simpa using hi)
    omega

lemma readsBackFrom_append {base : ℕ} {gs1 gs2 : List Gate}
    (h1 : ReadsBackFrom base gs1)
    (h2 : ReadsBackFrom (base + gs1.length) gs2) : ReadsBackFrom base (gs1 ++ gs2) := by
  intro j hj i hi
  by_cases hlt : j < gs1.length
  · rw [getD_append_left _ _ _ _ hlt] at hi
    exact h1 j hlt i hi
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hlt
    rw [getD_append_right _ _ _ _ hge] at hi
    have hj' : j - gs1.length < gs2.length := by
      simp at hj; omega
    have h := h2 (j - gs1.length) hj' i hi
    omega

lemma readsBackFrom_singleton {base : ℕ} {g : Gate} (hg : ∀ i ∈ g.inputs, i < base) :
    ReadsBackFrom base [g] :=
  readsBackFrom_cons hg (readsBackFrom_nil _)

lemma evalGates_getD_gate (gs : List Gate) (x : List Bool)
    (hrb : ReadsBackFrom x.length gs) (j : ℕ) (hj : j < gs.length) :
    (evalGates gs x).getD (x.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval
        ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun w => (evalGates gs x).getD w false) := by
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    have h1 : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.trans (by simp)
  have hget : gs.getD j ⟨GateOp.or, []⟩ = gs[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have htake_len : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hlt_pre : x.length + j < x.length + (gs.take j ++ [gs[j]]).length := by
    rw [List.length_append, htake_len]
    simp
  have hval : (evalGates gs x).getD (x.length + j) false =
      (evalGates (gs.take j ++ [gs[j]]) x).getD (x.length + j) false := by
    conv_lhs => rw [hsplit]
    exact evalGates_append_getD_lt (gs.take j ++ [gs[j]]) (gs.drop (j + 1)) x (x.length + j) hlt_pre
  rw [hval, evalGates_append, evalGates_singleton]
  have hlen_take : (evalGates (gs.take j) x).length = x.length + j := by
    rw [evalGates_length, htake_len]
  rw [getD_append_right _ _ _ _ (by omega)]
  have hsub : x.length + j - (evalGates (gs.take j) x).length = 0 := by omega
  rw [hsub]
  simp only [List.getD_cons_zero, hget]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hw_lt : w < x.length + j := hrb j hj w (by rw [hget]; exact hw)
  have hpre1 : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
  conv_rhs => rw [hpre1]
  rw [evalGates_append_getD_lt (gs.take j) (gs.drop j) x w (by rw [htake_len]; exact hw_lt)]

lemma oneEach_length {n m : ℕ} (u : Fin n) (v : Fin m) :
    (oneEach u v).length = n + m := by
  simp [oneEach]

lemma oneEach_getD_left {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) (hw : w < n) :
    (oneEach u v).getD w false = decide (u = ⟨w, hw⟩) := by
  unfold oneEach
  rw [getD_append_left _ _ _ _ (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw, eq_comm]

lemma oneEach_getD_right {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) (hw1 : n ≤ w) (hw2 : w < n + m) :
    (oneEach u v).getD w false = decide (v = ⟨w - n, by omega⟩) := by
  unfold oneEach
  rw [getD_append_right _ _ _ _ (by simp [hw1])]
  have hlt : w - n < m := by omega
  simp [List.getD_eq_getElem?_getD, hlt, eq_comm]

def dualOp : GateOp → GateOp
  | GateOp.and => GateOp.or
  | GateOp.or => GateOp.and
  | op => op

lemma dualOp_mem {op : GateOp} (h : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    dualOp op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
  rcases h with rfl | rfl <;> simp [dualOp]

lemma all_not_eq_not_any (l : List Bool) :
    (l.all fun b => !b) = !(l.any id) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp [ih]

lemma any_not_eq_not_all (l : List Bool) :
    (l.any fun b => !b) = !(l.all id) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp [ih]

lemma eval_dualOp {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (s : Bool) (l : List Bool) :
    (if s then op else dualOp op).eval (l.map fun b => b == s) = (op.eval l == s) := by
  rcases hop with rfl | rfl <;> cases s
  · simp [dualOp, GateOp.eval, any_not_eq_not_all]
  · simp [GateOp.eval]
  · simp [dualOp, GateOp.eval, all_not_eq_not_any]
  · simp [GateOp.eval]

def CompPair {a : ℕ} (S T : Finset (Fin a)) : Prop :=
  Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Finset.univ

lemma compPair_symm {a : ℕ} {S T : Finset (Fin a)} (h : CompPair S T) : CompPair T S := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · rw [Finset.union_comm] at h; exact Or.inr (Or.inr (Or.inr h))

lemma compPair_compl_left {a : ℕ} {S T : Finset (Fin a)} (h : CompPair S T) : CompPair Sᶜ T := by
  rcases h with h | h | h | h
  · right; right; left
    intro x hx
    rw [Finset.mem_compl]
    exact Finset.disjoint_right.mp h hx
  · right; right; right
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ S
    · exact Or.inr (h hx)
    · exact Or.inl hx
  · left
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_compl] at hx1
    exact hx1 (h hx2)
  · right; left
    intro x hx
    rw [Finset.mem_compl] at hx
    have hmem : x ∈ S ∪ T := by rw [h]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hmem with hS | hT
    · exact absurd hS hx
    · exact hT

lemma compPair_compl_right {a : ℕ} {S T : Finset (Fin a)} (h : CompPair S T) : CompPair S Tᶜ :=
  compPair_symm (compPair_compl_left (compPair_symm h))

def Laminar {α : Type} (L : Finset (Finset α)) : Prop :=
  ∀ U ∈ L, ∀ V ∈ L, Disjoint U V ∨ U ⊆ V ∨ V ⊆ U

lemma laminar_of_compatible {a : ℕ} (ha : 2 ≤ a) (F : Finset (Finset (Fin a)))
    (hF : ∀ S ∈ F, ∀ T ∈ F, CompPair S T) :
    let r : Fin a := ⟨0, by omega⟩
    let B : Finset (Fin a) := Finset.univ.erase r
    let L : Finset (Finset (Fin a)) :=
      F.filter (fun S => r ∉ S) ∪ (F.filter (fun S => r ∈ S)).image (fun S => Sᶜ)
    Laminar L ∧ (∀ U ∈ L, U ⊆ B) ∧
      (∀ S ∈ F, (r ∉ S → S ∈ L) ∧ (r ∈ S → Sᶜ ∈ L)) := by
  intro r B L
  have hnotr : ∀ U ∈ L, r ∉ U := by
    intro U hU
    rcases Finset.mem_union.mp hU with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · rcases Finset.mem_image.mp h2 with ⟨S, hS, rfl⟩
      rw [Finset.mem_compl]
      exact not_not.mpr (Finset.mem_filter.mp hS).2
  have hF_or : ∀ U ∈ L, U ∈ F ∨ Uᶜ ∈ F := by
    intro U hU
    rcases Finset.mem_union.mp hU with h1 | h2
    · exact Or.inl (Finset.mem_filter.mp h1).1
    · rcases Finset.mem_image.mp h2 with ⟨S, hS, rfl⟩
      rw [compl_compl]
      exact Or.inr (Finset.mem_filter.mp hS).1
  refine ⟨?_, ?_, ?_⟩
  · intro U hU V hV
    have hcomp : CompPair U V := by
      rcases hF_or U hU with hUF | hUcF <;> rcases hF_or V hV with hVF | hVcF
      · exact hF U hUF V hVF
      · simpa [compl_compl] using compPair_compl_right (hF U hUF Vᶜ hVcF)
      · simpa [compl_compl] using compPair_compl_left (hF Uᶜ hUcF V hVF)
      · simpa [compl_compl] using compPair_compl_left (compPair_compl_right (hF Uᶜ hUcF Vᶜ hVcF))
    rcases hcomp with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      have hr : r ∈ U ∪ V := by rw [h]; exact Finset.mem_univ r
      rcases Finset.mem_union.mp hr with h1 | h2
      · exact hnotr U hU h1
      · exact hnotr V hV h2
  · intro U hU x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ x⟩
    rintro rfl
    exact hnotr U hU hx
  · intro S hS
    refine ⟨?_, ?_⟩
    · intro hr
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hr⟩)
    · intro hr
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hr⟩, rfl⟩)

inductive BTree (α : Type) where
  | leaf (x : α)
  | node (l r : BTree α)

def BTree.leaves {α : Type} [DecidableEq α] : BTree α → Finset α
  | .leaf x => {x}
  | .node l r => l.leaves ∪ r.leaves

def BTree.numNodes {α : Type} : BTree α → ℕ
  | .leaf _ => 0
  | .node l r => l.numNodes + r.numNodes + 1

def BTree.DisjointSubtrees {α : Type} [DecidableEq α] : BTree α → Prop
  | .leaf _ => True
  | .node l r => Disjoint l.leaves r.leaves ∧ l.DisjointSubtrees ∧ r.DisjointSubtrees

def BTree.HasSubtree {α : Type} [DecidableEq α] : BTree α → Finset α → Prop
  | .leaf x, S => S = {x}
  | .node l r, S => S = l.leaves ∪ r.leaves ∨ l.HasSubtree S ∨ r.HasSubtree S

lemma BTree.leaves_card {α : Type} [DecidableEq α] (t : BTree α) (hd : t.DisjointSubtrees) :
    t.leaves.card = t.numNodes + 1 := by
  induction t with
  | leaf x => simp [BTree.leaves, BTree.numNodes]
  | node l r ihl ihr =>
    rcases hd with ⟨hdisj, hdl, hdr⟩
    simp only [BTree.leaves, BTree.numNodes, Finset.card_union_of_disjoint hdisj, ihl hdl, ihr hdr]
    omega

lemma BTree.hasSubtree_self {α : Type} [DecidableEq α] (t : BTree α) : t.HasSubtree t.leaves := by
  cases t with
  | leaf x => rfl
  | node l r => exact Or.inl rfl

lemma BTree.hasSubtree_singleton {α : Type} [DecidableEq α] (t : BTree α) {x : α}
    (hx : x ∈ t.leaves) : t.HasSubtree {x} := by
  induction t with
  | leaf y =>
    simp only [BTree.leaves, Finset.mem_singleton] at hx
    simp [BTree.HasSubtree, hx]
  | node l r ihl ihr =>
    simp only [BTree.leaves, Finset.mem_union] at hx
    rcases hx with hl | hr
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

lemma exists_btree_of_laminar {α : Type} [DecidableEq α] (L : Finset (Finset α)) (hL : Laminar L) :
    ∀ (k : ℕ) (B' : Finset α), B'.card = k → B'.Nonempty →
      ∃ t : BTree α, t.leaves = B' ∧ t.DisjointSubtrees ∧
        ∀ S ∈ L, S.Nonempty → S ⊆ B' → t.HasSubtree S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B' hcard hne
    by_cases hk1 : k = 1
    · have hcard1 : B'.card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
      refine ⟨.leaf x, rfl, trivial, ?_⟩
      intro S _ hSne hSsub
      have hcardS : S.card = 1 := by
        have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
        have h2 : S.card ≤ ({x} : Finset α).card := Finset.card_le_card hSsub
        simp at h2; omega
      exact Finset.eq_of_subset_of_card_le hSsub (by simp [hcardS])
    · have hk2 : 2 ≤ k := by
        have hpos : 0 < B'.card := Finset.Nonempty.card_pos hne
        omega
      let P : Finset (Finset α) := L.filter (fun S => S.Nonempty ∧ S ⊂ B')
      have hM_exists : ∃ M : Finset α, M.Nonempty ∧ M ⊂ B' ∧
          ∀ S ∈ P, S ⊆ M ∨ Disjoint S M := by
        by_cases hP : P.Nonempty
        · rcases Finset.exists_max_image P Finset.card hP with ⟨M, hMP, hMmax⟩
          have hMF := Finset.mem_filter.mp hMP
          refine ⟨M, hMF.2.1, hMF.2.2, ?_⟩
          intro S hSP
          have hSF := Finset.mem_filter.mp hSP
          rcases hL S hSF.1 M hMF.1 with hdisj | hsub | hsup
          · exact Or.inr hdisj
          · exact Or.inl hsub
          · have hle : S.card ≤ M.card := hMmax S hSP
            have heq : M = S := Finset.eq_of_subset_of_card_le hsup hle
            exact Or.inl (heq ▸ Finset.Subset.rfl)
        · rcases hne with ⟨x, hx⟩
          refine ⟨{x}, Finset.singleton_nonempty x, ?_, ?_⟩
          · rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
            intro heq
            have h1 : ({x} : Finset α).card = B'.card := congrArg Finset.card heq
            simp [hcard] at h1
            omega
          · intro S hSP
            exact absurd ⟨S, hSP⟩ hP
      rcases hM_exists with ⟨M, hMne, hMssub, hMprop⟩
      let B2 : Finset α := B' \ M
      have hMsub : M ⊆ B' := hMssub.subset
      have hB2ne : B2.Nonempty := by
        rcases Finset.exists_of_ssubset hMssub with ⟨y, hyB, hyM⟩
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyM⟩⟩
      have hdisj : Disjoint M B2 := Finset.disjoint_sdiff
      have hunion : M ∪ B2 = B' := Finset.union_sdiff_of_subset hMsub
      have hMlt : M.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hMssub
      have hB2lt : B2.card < k := by
        have hsum : M.card + B2.card = B'.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hMpos : 0 < M.card := Finset.Nonempty.card_pos hMne
        omega
      rcases ih M.card hMlt M rfl hMne with ⟨t1, ht1leaves, ht1disj, ht1sub⟩
      rcases ih B2.card hB2lt B2 rfl hB2ne with ⟨t2, ht2leaves, ht2disj, ht2sub⟩
      refine ⟨.node t1 t2, ?_, ?_, ?_⟩
      · simp [BTree.leaves, ht1leaves, ht2leaves, hunion]
      · exact ⟨by rw [ht1leaves, ht2leaves]; exact hdisj, ht1disj, ht2disj⟩
      · intro S hSL hSne hSsub
        by_cases hSeq : S = B'
        · left
          rw [ht1leaves, ht2leaves, hunion, hSeq]
        · have hSssub : S ⊂ B' := Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hSeq⟩
          have hSP : S ∈ P := Finset.mem_filter.mpr ⟨hSL, hSne, hSssub⟩
          rcases hMprop S hSP with hSM | hSdisj
          · exact Or.inr (Or.inl (ht1sub S hSL hSne hSM))
          · have hSB2 : S ⊆ B2 := by
              intro x hx
              exact Finset.mem_sdiff.mpr ⟨hSsub hx, Finset.disjoint_left.mp hSdisj hx⟩
            exact Or.inr (Or.inr (ht2sub S hSL hSne hSB2))

inductive WTree (α : Type) where
  | leaf (x : α) (w : ℕ)
  | node (l r : WTree α) (w : ℕ)

def WTree.wire {α : Type} : WTree α → ℕ
  | .leaf _ w => w
  | .node _ _ w => w

def WTree.leaves {α : Type} [DecidableEq α] : WTree α → Finset α
  | .leaf x _ => {x}
  | .node l r _ => l.leaves ∪ r.leaves

def WTree.numNodes {α : Type} : WTree α → ℕ
  | .leaf _ _ => 0
  | .node l r _ => l.numNodes + r.numNodes + 1

def WTree.DisjointSubtrees {α : Type} [DecidableEq α] : WTree α → Prop
  | .leaf _ _ => True
  | .node l r _ => Disjoint l.leaves r.leaves ∧ l.DisjointSubtrees ∧ r.DisjointSubtrees

def WTree.HasSubtree {α : Type} [DecidableEq α] : WTree α → Finset α → Prop
  | .leaf x _, S => S = {x}
  | .node l r _, S => S = l.leaves ∪ r.leaves ∨ l.HasSubtree S ∨ r.HasSubtree S

def WTree.AllWiresLt {α : Type} (bound : ℕ) : WTree α → Prop
  | .leaf _ w => w < bound
  | .node l r w => w < bound ∧ l.AllWiresLt bound ∧ r.AllWiresLt bound

lemma WTree.allWiresLt_mono {α : Type} {b1 b2 : ℕ} (h : b1 ≤ b2) {wt : WTree α}
    (hw : wt.AllWiresLt b1) : wt.AllWiresLt b2 := by
  induction wt with
  | leaf x w => exact Nat.lt_of_lt_of_le hw h
  | node l r w ihl ihr =>
    exact ⟨Nat.lt_of_lt_of_le hw.1 h, ihl hw.2.1, ihr hw.2.2⟩

lemma WTree.wire_lt_of_allWiresLt {α : Type} {bound : ℕ} {wt : WTree α}
    (hw : wt.AllWiresLt bound) : wt.wire < bound := by
  cases wt with
  | leaf _ _ => exact hw
  | node _ _ _ => exact hw.1

def WTree.DownCorrect {α : Type} [DecidableEq α] (ws : List Bool) (coord : α) : WTree α → Prop
  | .leaf x w => ws.getD w false = decide (coord ∈ ({x} : Finset α))
  | .node l r w =>
    ws.getD w false = decide (coord ∈ l.leaves ∪ r.leaves) ∧
    l.DownCorrect ws coord ∧ r.DownCorrect ws coord

lemma WTree.downCorrect_root {α : Type} [DecidableEq α] {ws : List Bool} {coord : α} {wt : WTree α}
    (hc : wt.DownCorrect ws coord) : ws.getD wt.wire false = decide (coord ∈ wt.leaves) := by
  cases wt with
  | leaf _ _ => exact hc
  | node _ _ _ => exact hc.1

lemma WTree.downCorrect_extend {α : Type} [DecidableEq α] {gs : List Gate} {ws : List Bool}
    {coord : α} {wt : WTree α} (hlt : wt.AllWiresLt ws.length) (hc : wt.DownCorrect ws coord) :
    wt.DownCorrect (evalGates gs ws) coord := by
  induction wt with
  | leaf x w =>
    rw [WTree.DownCorrect, evalGates_getD_lt gs ws w hlt]
    exact hc
  | node l r w ihl ihr =>
    refine ⟨?_, ihl hlt.2.1 hc.2.1, ihr hlt.2.2 hc.2.2⟩
    rw [evalGates_getD_lt gs ws w hlt.1]
    exact hc.1

def WTree.downPairs {α : Type} [DecidableEq α] : WTree α → List (Finset α × ℕ)
  | .leaf x w => [({x}, w)]
  | .node l r w => (l.leaves ∪ r.leaves, w) :: (l.downPairs ++ r.downPairs)

lemma WTree.mem_downPairs_of_hasSubtree {α : Type} [DecidableEq α] (wt : WTree α) (S : Finset α)
    (h : wt.HasSubtree S) : ∃ w, (S, w) ∈ wt.downPairs := by
  induction wt with
  | leaf x w =>
    simp only [WTree.HasSubtree] at h
    exact ⟨w, by simp [WTree.downPairs, h]⟩
  | node l r w ihl ihr =>
    rcases h with rfl | hl | hr
    · exact ⟨w, by simp [WTree.downPairs]⟩
    · rcases ihl hl with ⟨w', hw'⟩
      exact ⟨w', by simp [WTree.downPairs, hw']⟩
    · rcases ihr hr with ⟨w', hw'⟩
      exact ⟨w', by simp [WTree.downPairs, hw']⟩

lemma WTree.downPairs_wire_lt {α : Type} [DecidableEq α] {bound : ℕ} {wt : WTree α}
    (hlt : wt.AllWiresLt bound) : ∀ p ∈ wt.downPairs, p.2 < bound := by
  induction wt with
  | leaf x w =>
    intro p hp
    simp [WTree.downPairs] at hp
    rw [hp]
    exact hlt
  | node l r w ihl ihr =>
    intro p hp
    simp only [WTree.downPairs, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | h1 | h2
    · exact hlt.1
    · exact ihl hlt.2.1 p h1
    · exact ihr hlt.2.2 p h2

lemma WTree.downPairs_correct {α : Type} [DecidableEq α] {ws : List Bool} {coord : α} {wt : WTree α}
    (hc : wt.DownCorrect ws coord) :
    ∀ p ∈ wt.downPairs, ws.getD p.2 false = decide (coord ∈ p.1) := by
  induction wt with
  | leaf x w =>
    intro p hp
    simp [WTree.downPairs] at hp
    rw [hp]
    exact hc
  | node l r w ihl ihr =>
    intro p hp
    simp only [WTree.downPairs, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | h1 | h2
    · exact hc.1
    · exact ihl hc.2.1 p h1
    · exact ihr hc.2.2 p h2

def buildDown {a : ℕ} (inWire : Fin a → ℕ) (base : ℕ) : BTree (Fin a) → List Gate × WTree (Fin a)
  | .leaf x => ([], .leaf x (inWire x))
  | .node l r =>
    let pL := buildDown inWire base l
    let pR := buildDown inWire (base + pL.1.length) r
    let w := base + pL.1.length + pR.1.length
    (pL.1 ++ pR.1 ++ [⟨GateOp.or, [pL.2.wire, pR.2.wire]⟩], .node pL.2 pR.2 w)

lemma buildDown_spec {a : ℕ} (inWire : Fin a → ℕ) (t : BTree (Fin a)) :
    ∀ (base : ℕ), (∀ x, inWire x < base) →
      (buildDown inWire base t).1.length = t.numNodes ∧
      AllMono2 (buildDown inWire base t).1 ∧
      ReadsBackFrom base (buildDown inWire base t).1 ∧
      (buildDown inWire base t).2.leaves = t.leaves ∧
      (buildDown inWire base t).2.numNodes = t.numNodes ∧
      (t.DisjointSubtrees → (buildDown inWire base t).2.DisjointSubtrees) ∧
      (buildDown inWire base t).2.AllWiresLt (base + (buildDown inWire base t).1.length) ∧
      (∀ S, t.HasSubtree S → (buildDown inWire base t).2.HasSubtree S) ∧
      (∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
        (∀ x : Fin a, ws0.getD (inWire x) false = decide (coord = x)) →
        (buildDown inWire base t).2.DownCorrect (evalGates (buildDown inWire base t).1 ws0) coord) := by
  induction t with
  | leaf x =>
    intro base hin
    refine ⟨rfl, allMono2_nil, readsBackFrom_nil base, rfl, rfl, fun _ => trivial,
      ?_, fun _ h => h, ?_⟩
    · have := hin x
      change inWire x < base + 0
      omega
    · intro ws0 coord _ hval
      change ws0.getD (inWire x) false = decide (coord ∈ ({x} : Finset (Fin a)))
      rw [hval x]
      simp
  | node l r ihl ihr =>
    intro base hin
    simp only [buildDown]
    set pL := buildDown inWire base l with hpL
    set pR := buildDown inWire (base + pL.1.length) r with hpR
    have hL := ihl base hin
    rw [← hpL] at hL
    have hR := ihr (base + pL.1.length) (fun x => Nat.lt_of_lt_of_le (hin x) (Nat.le_add_right _ _))
    rw [← hpR] at hR
    rcases hL with ⟨hLlen, hLmono, hLrb, hLleaves, hLnodes, hLdisj, hLlt, hLsub, hLcorr⟩
    rcases hR with ⟨hRlen, hRmono, hRrb, hRleaves, hRnodes, hRdisj, hRlt, hRsub, hRcorr⟩
    set w := base + pL.1.length + pR.1.length
    set gTop : Gate := ⟨GateOp.or, [pL.2.wire, pR.2.wire]⟩
    set gs := pL.1 ++ pR.1 ++ [gTop]
    have hlen : gs.length = l.numNodes + r.numNodes + 1 := by
      simp only [gs, List.length_append, List.length_singleton, hLlen, hRlen]
    have hLwire : pL.2.wire < w := by
      have := WTree.wire_lt_of_allWiresLt hLlt
      omega
    have hRwire : pR.2.wire < w := by
      have := WTree.wire_lt_of_allWiresLt hRlt
      omega
    have hmono : AllMono2 gs := by
      apply allMono2_append (allMono2_append hLmono hRmono)
      apply allMono2_cons
      · exact ⟨by simp [gTop], by simp [gTop]⟩
      · exact allMono2_nil
    have hrb : ReadsBackFrom base gs := by
      apply readsBackFrom_append (readsBackFrom_append hLrb hRrb)
      have hlen12 : base + (pL.1 ++ pR.1).length = w := by simp [w]; omega
      rw [hlen12]
      apply readsBackFrom_singleton
      intro i hi
      simp only [gTop, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hLwire
      · exact hRwire
    have hlt_all : (WTree.node pL.2 pR.2 w).AllWiresLt (base + gs.length) := by
      refine ⟨by simp [gs, w]; omega, ?_, ?_⟩
      · exact WTree.allWiresLt_mono (by simp [gs]) hLlt
      · exact WTree.allWiresLt_mono (by simp [gs]; omega) hRlt
    refine ⟨hlen, hmono, hrb, ?_, ?_, ?_, hlt_all, ?_, ?_⟩
    · simp only [WTree.leaves, BTree.leaves, hLleaves, hRleaves]
    · simp only [WTree.numNodes, BTree.numNodes, hLnodes, hRnodes]
    · intro hd
      exact ⟨by rw [hLleaves, hRleaves]; exact hd.1, hLdisj hd.2.1, hRdisj hd.2.2⟩
    · intro S hS
      rcases hS with rfl | hSl | hSr
      · exact Or.inl (by rw [hLleaves, hRleaves])
      · exact Or.inr (Or.inl (hLsub S hSl))
      · exact Or.inr (Or.inr (hRsub S hSr))
    · intro ws0 coord hws0len hval
      set ws1 := evalGates pL.1 ws0
      set ws2 := evalGates pR.1 ws1
      set ws3 := evalGates [gTop] ws2
      have hws3eq : evalGates gs ws0 = ws3 := by
        simp [gs, ws3, ws2, ws1, evalGates_append]
      rw [hws3eq]
      have hws1len : ws1.length = base + pL.1.length := by
        rw [evalGates_length, hws0len]
      have hws2len : ws2.length = w := by
        rw [evalGates_length, hws1len]
      have hLcorr1 : pL.2.DownCorrect ws1 coord := hLcorr ws0 coord hws0len hval
      have hLcorr2 : pL.2.DownCorrect ws2 coord :=
        WTree.downCorrect_extend (by rw [hws1len]; exact hLlt) hLcorr1
      have hRcorr2 : pR.2.DownCorrect ws2 coord := by
        apply hRcorr ws1 coord hws1len
        intro x
        have hinx := hin x
        rw [evalGates_getD_lt pL.1 ws0 (inWire x) (by omega)]
        exact hval x
      have hLcorr3 : pL.2.DownCorrect ws3 coord :=
        WTree.downCorrect_extend (WTree.allWiresLt_mono (by rw [hws2len]; omega) hLlt) hLcorr2
      have hRcorr3 : pR.2.DownCorrect ws3 coord :=
        WTree.downCorrect_extend (by rw [hws2len]; exact hRlt) hRcorr2
      refine ⟨?_, hLcorr3, hRcorr3⟩
      rw [show ws3 = ws2 ++ [gTop.op.eval (gTop.inputs.map fun i => ws2.getD i false)] from rfl]
      rw [getD_append_right _ _ _ _ (by omega)]
      have hsub : w - ws2.length = 0 := by omega
      rw [hsub]
      simp only [List.getD_cons_zero, gTop, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [WTree.downCorrect_root hLcorr2, WTree.downCorrect_root hRcorr2]
      simp

def buildUp {a : ℕ} (base compWire : ℕ) :
    WTree (Fin a) → List Gate × List (Finset (Fin a) × ℕ)
  | .leaf x _ => ([], [({x}, compWire)])
  | .node wl wr _ =>
    let wCompL := base
    let wCompR := base + 1
    let gL : Gate := ⟨GateOp.or, [compWire, wr.wire]⟩
    let gR : Gate := ⟨GateOp.or, [compWire, wl.wire]⟩
    let pL := buildUp (base + 2) wCompL wl
    let pR := buildUp (base + 2 + pL.1.length) wCompR wr
    (gL :: gR :: (pL.1 ++ pR.1), (wl.leaves ∪ wr.leaves, compWire) :: (pL.2 ++ pR.2))

lemma buildUp_spec {a : ℕ} (wt : WTree (Fin a)) :
    ∀ (base compWire : ℕ),
      wt.DisjointSubtrees →
      compWire < base →
      wt.AllWiresLt base →
      (buildUp base compWire wt).1.length = 2 * wt.numNodes ∧
      AllMono2 (buildUp base compWire wt).1 ∧
      ReadsBackFrom base (buildUp base compWire wt).1 ∧
      (∀ p ∈ (buildUp base compWire wt).2, p.2 < base + (buildUp base compWire wt).1.length) ∧
      (∀ S, wt.HasSubtree S → ∃ w, (S, w) ∈ (buildUp base compWire wt).2) ∧
      (∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
        ws0.getD compWire false = decide (coord ∉ wt.leaves) →
        wt.DownCorrect ws0 coord →
        ∀ p ∈ (buildUp base compWire wt).2,
          (evalGates (buildUp base compWire wt).1 ws0).getD p.2 false = decide (coord ∉ p.1)) := by
  induction wt with
  | leaf x w =>
    intro base compWire _ hcomp _
    refine ⟨rfl, allMono2_nil, readsBackFrom_nil base, ?_, ?_, ?_⟩
    · intro p hp
      simp only [buildUp, List.mem_singleton] at hp
      rw [hp]
      simp [buildUp]; omega
    · intro S hS
      simp only [WTree.HasSubtree] at hS
      exact ⟨compWire, by simp [buildUp, hS]⟩
    · intro ws0 coord _ hcompVal _ p hp
      simp only [buildUp, List.mem_singleton] at hp
      rw [hp]
      exact hcompVal
  | node wl wr w ihl ihr =>
    intro base compWire hd hcomp hlt
    rcases hd with ⟨hdisj, hdl, hdr⟩
    rcases hlt with ⟨_, hltL, hltR⟩
    simp only [buildUp]
    set gL : Gate := ⟨GateOp.or, [compWire, wr.wire]⟩
    set gR : Gate := ⟨GateOp.or, [compWire, wl.wire]⟩
    set pL := buildUp (base + 2) base wl with hpL
    set pR := buildUp (base + 2 + pL.1.length) (base + 1) wr with hpR
    have hL := ihl (base + 2) base hdl (by omega) (WTree.allWiresLt_mono (by omega) hltL)
    rw [← hpL] at hL
    have hR := ihr (base + 2 + pL.1.length) (base + 1) hdr (by omega)
      (WTree.allWiresLt_mono (by omega) hltR)
    rw [← hpR] at hR
    rcases hL with ⟨hLlen, hLmono, hLrb, hLpLt, hLsub, hLcorr⟩
    rcases hR with ⟨hRlen, hRmono, hRrb, hRpLt, hRsub, hRcorr⟩
    set gs := gL :: gR :: (pL.1 ++ pR.1)
    set ps := (wl.leaves ∪ wr.leaves, compWire) :: (pL.2 ++ pR.2)
    have hlen : gs.length = 2 * (wl.numNodes + wr.numNodes + 1) := by
      simp only [gs, List.length_cons, List.length_append, hLlen, hRlen]; omega
    have hmono : AllMono2 gs := by
      apply allMono2_cons ⟨by simp [gL], by simp [gL]⟩
      apply allMono2_cons ⟨by simp [gR], by simp [gR]⟩
      exact allMono2_append hLmono hRmono
    have hrb : ReadsBackFrom base gs := by
      apply readsBackFrom_cons
      · intro i hi
        simp only [gL, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact hcomp
        · exact WTree.wire_lt_of_allWiresLt hltR
      · apply readsBackFrom_cons
        · intro i hi
          simp only [gR, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · omega
          · have := WTree.wire_lt_of_allWiresLt hltL; omega
        · exact readsBackFrom_append hLrb hRrb
    refine ⟨hlen, hmono, hrb, ?_, ?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | h1 | h2
      · simp only [gs, List.length_cons, List.length_append]; omega
      · have := hLpLt p h1; simp only [gs, List.length_cons, List.length_append]; omega
      · have := hRpLt p h2; simp only [gs, List.length_cons, List.length_append]; omega
    · intro S hS
      rcases hS with rfl | hSl | hSr
      · exact ⟨compWire, by simp [ps]⟩
      · rcases hLsub S hSl with ⟨w', hw'⟩
        exact ⟨w', by simp [ps, hw']⟩
      · rcases hRsub S hSr with ⟨w', hw'⟩
        exact ⟨w', by simp [ps, hw']⟩
    · intro ws0 coord hws0len hcompVal hdown p hp
      set ws1 := evalGates [gL, gR] ws0
      set ws2 := evalGates pL.1 ws1
      set ws3 := evalGates pR.1 ws2
      have hws3eq : evalGates gs ws0 = ws3 := by
        have hgs : gs = [gL, gR] ++ pL.1 ++ pR.1 := rfl
        rw [hgs, evalGates_append, evalGates_append]
      rw [hws3eq]
      have hws1len : ws1.length = base + 2 := by
        rw [evalGates_length, hws0len]; rfl
      have hws2len : ws2.length = base + 2 + pL.1.length := by
        rw [evalGates_length, hws1len]
      have hgL_val : ws1.getD base false = decide (coord ∉ wl.leaves) := by
        have hws1_eq : ws1 = (ws0 ++ [gL.op.eval (gL.inputs.map fun i => ws0.getD i false)]) ++
            [gR.op.eval (gR.inputs.map fun i =>
              (ws0 ++ [gL.op.eval (gL.inputs.map fun i => ws0.getD i false)]).getD i false)] := rfl
        rw [hws1_eq, getD_append_left _ _ _ _ (by simp [hws0len])]
        rw [getD_append_right _ _ _ _ (by omega)]
        have hsub : base - ws0.length = 0 := by omega
        rw [hsub]
        simp only [List.getD_cons_zero, gL, GateOp.eval, List.map_cons, List.map_nil,
          List.any_cons, List.any_nil, id_eq, Bool.or_false]
        rw [hcompVal, WTree.downCorrect_root hdown.2.2]
        simp only [WTree.leaves]
        by_cases hcL : coord ∈ wl.leaves
        · have hcR : coord ∉ wr.leaves := Finset.disjoint_left.mp hdisj hcL
          simp [hcL, hcR]
        · by_cases hcR : coord ∈ wr.leaves <;> simp [hcL, hcR]
      have hgR_val : ws1.getD (base + 1) false = decide (coord ∉ wr.leaves) := by
        set ws0' := ws0 ++ [gL.op.eval (gL.inputs.map fun i => ws0.getD i false)]
        have hws0'len : ws0'.length = base + 1 := by simp [ws0', hws0len]
        have hws1_eq : ws1 = ws0' ++ [gR.op.eval (gR.inputs.map fun i => ws0'.getD i false)] := rfl
        rw [hws1_eq, getD_append_right _ _ _ _ (by omega)]
        have hsub : base + 1 - ws0'.length = 0 := by omega
        rw [hsub]
        simp only [List.getD_cons_zero, gR, GateOp.eval, List.map_cons, List.map_nil,
          List.any_cons, List.any_nil, id_eq, Bool.or_false]
        rw [getD_append_left _ _ _ _ (by omega),
          getD_append_left _ _ _ _ (by rw [hws0len]; exact WTree.wire_lt_of_allWiresLt hltL)]
        rw [hcompVal, WTree.downCorrect_root hdown.2.1]
        simp only [WTree.leaves]
        by_cases hcR : coord ∈ wr.leaves
        · have hcL : coord ∉ wl.leaves := Finset.disjoint_right.mp hdisj hcR
          simp [hcL, hcR]
        · by_cases hcL : coord ∈ wl.leaves <;> simp [hcL, hcR]
      have hdownL1 : wl.DownCorrect ws1 coord :=
        WTree.downCorrect_extend (by rw [hws0len]; exact hltL) hdown.2.1
      have hdownR1 : wr.DownCorrect ws1 coord :=
        WTree.downCorrect_extend (by rw [hws0len]; exact hltR) hdown.2.2
      have hdownR2 : wr.DownCorrect ws2 coord :=
        WTree.downCorrect_extend (WTree.allWiresLt_mono (by rw [hws1len]; omega) hltR) hdownR1
      have hgR_val2 : ws2.getD (base + 1) false = decide (coord ∉ wr.leaves) := by
        rw [evalGates_getD_lt pL.1 ws1 (base + 1) (by rw [hws1len]; omega)]
        exact hgR_val
      simp only [ps, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | h1 | h2
      · rw [evalGates_getD_lt pR.1 ws2 compWire (by rw [hws2len]; omega)]
        rw [evalGates_getD_lt pL.1 ws1 compWire (by rw [hws1len]; omega)]
        rw [evalGates_getD_lt [gL, gR] ws0 compWire (by omega)]
        exact hcompVal
      · rw [evalGates_getD_lt pR.1 ws2 p.2 (by rw [hws2len]; exact hLpLt p h1)]
        exact hLcorr ws1 coord hws1len hgL_val hdownL1 p h1
      · exact hRcorr ws2 coord hws2len hgR_val2 hdownR2 p h2

lemma build_compatible_block {a : ℕ} (ha : 2 ≤ a) (F : Finset (Finset (Fin a)))
    (hF : ∀ S ∈ F, ∀ T ∈ F, CompPair S T)
    (inWire : Fin a → ℕ) (base cFalse cTrue : ℕ)
    (hin : ∀ x, inWire x < base) (hcf : cFalse < base) (hct : cTrue < base) :
    ∃ gs : List Gate,
      gs.length = 3 * a - 6 ∧
      AllMono2 gs ∧
      ReadsBackFrom base gs ∧
      (∀ S ∈ F, ∀ pol : Bool, ∃ w < base + gs.length,
        ∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
          ws0.getD cFalse false = false →
          ws0.getD cTrue false = true →
          (∀ x : Fin a, ws0.getD (inWire x) false = decide (coord = x)) →
          (evalGates gs ws0).getD w false = (decide (coord ∈ S) == pol)) ∧
      (∀ x : Fin a, ∃ w < base + gs.length,
        ∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
          (∀ y : Fin a, ws0.getD (inWire y) false = decide (coord = y)) →
          (evalGates gs ws0).getD w false = !(decide (coord = x))) := by
  let r : Fin a := ⟨0, by omega⟩
  let B : Finset (Fin a) := Finset.univ.erase r
  have hBcard : B.card = a - 1 := by
    simp [B]
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hlam_all := laminar_of_compatible ha F hF
  set L : Finset (Finset (Fin a)) :=
    F.filter (fun S => r ∉ S) ∪ (F.filter (fun S => r ∈ S)).image (fun S => Sᶜ)
  rcases hlam_all with ⟨hLlam, hLsub, hLmem⟩
  rcases exists_btree_of_laminar L hLlam B.card B rfl hBne with ⟨t, htleaves, htdisj, htsub⟩
  have htnum : t.numNodes = a - 2 := by
    have := BTree.leaves_card t htdisj
    rw [htleaves, hBcard] at this
    omega
  set pD := buildDown inWire base t with hpD
  have hD := buildDown_spec inWire t base hin
  rw [← hpD] at hD
  rcases hD with ⟨hDlen, hDmono, hDrb, hDleaves, hDnodes, hDdisj, hDlt, hDsub, hDcorr⟩
  have hwtdisj : pD.2.DisjointSubtrees := hDdisj htdisj
  set pU := buildUp (base + pD.1.length) (inWire r) pD.2 with hpU
  have hU := buildUp_spec pD.2 (base + pD.1.length) (inWire r) hwtdisj
      (Nat.lt_of_lt_of_le (hin r) (Nat.le_add_right _ _)) hDlt
  rw [← hpU] at hU
  rcases hU with ⟨hUlen, hUmono, hUrb, hUpLt, hUsub, hUcorr⟩
  set gs := pD.1 ++ pU.1
  have hgslen : gs.length = 3 * a - 6 := by
    simp only [gs, List.length_append, hDlen, hUlen, hDnodes, htnum]
    omega
  have hmono : AllMono2 gs := allMono2_append hDmono hUmono
  have hrb : ReadsBackFrom base gs := readsBackFrom_append hDrb hUrb
  have hDownWire : ∀ S, t.HasSubtree S → ∃ w < base + gs.length,
      ∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
        (∀ y : Fin a, ws0.getD (inWire y) false = decide (coord = y)) →
        (evalGates gs ws0).getD w false = decide (coord ∈ S) := by
    intro S hS
    rcases WTree.mem_downPairs_of_hasSubtree pD.2 S (hDsub S hS) with ⟨w, hw⟩
    have hwltD : w < base + pD.1.length := WTree.downPairs_wire_lt hDlt (S, w) hw
    refine ⟨w, by simp only [gs, List.length_append]; omega, ?_⟩
    intro ws0 coord hws0len hval
    rw [show evalGates gs ws0 = evalGates pU.1 (evalGates pD.1 ws0) from evalGates_append _ _ _]
    rw [evalGates_getD_lt pU.1 (evalGates pD.1 ws0) w (by rw [evalGates_length, hws0len]; exact hwltD)]
    exact WTree.downPairs_correct (hDcorr ws0 coord hws0len hval) (S, w) hw
  have hUpWire : ∀ S, t.HasSubtree S → ∃ w < base + gs.length,
      ∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
        (∀ y : Fin a, ws0.getD (inWire y) false = decide (coord = y)) →
        (evalGates gs ws0).getD w false = decide (coord ∉ S) := by
    intro S hS
    rcases hUsub S (hDsub S hS) with ⟨w, hw⟩
    have hwlt : w < base + pD.1.length + pU.1.length := hUpLt (S, w) hw
    refine ⟨w, by simp only [gs, List.length_append]; omega, ?_⟩
    intro ws0 coord hws0len hval
    rw [show evalGates gs ws0 = evalGates pU.1 (evalGates pD.1 ws0) from evalGates_append _ _ _]
    have hinr := hin r
    have hcomp_val : (evalGates pD.1 ws0).getD (inWire r) false = decide (coord ∉ pD.2.leaves) := by
      rw [evalGates_getD_lt pD.1 ws0 (inWire r) (by omega), hval r]
      rw [hDleaves, htleaves]
      simp [B]
    exact hUcorr (evalGates pD.1 ws0) coord (by rw [evalGates_length, hws0len]) hcomp_val
      (hDcorr ws0 coord hws0len hval) (S, w) hw
  refine ⟨gs, hgslen, hmono, hrb, ?_, ?_⟩
  · intro S hSF pol
    by_cases hSempty : S = ∅
    · subst hSempty
      refine ⟨if pol then cFalse else cTrue, ?_, ?_⟩
      · cases pol <;> simp <;> omega
      · intro ws0 coord hws0len hcfv hctv _
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalGates_getD_lt gs ws0 cTrue (by omega), hctv]; rfl
        · simp only [↓reduceIte]
          rw [evalGates_getD_lt gs ws0 cFalse (by omega), hcfv]; rfl
    · by_cases hSuniv : S = Finset.univ
      · subst hSuniv
        refine ⟨if pol then cTrue else cFalse, ?_, ?_⟩
        · cases pol <;> simp <;> omega
        · intro ws0 coord hws0len hcfv hctv _
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [evalGates_getD_lt gs ws0 cFalse (by omega), hcfv]; simp
          · simp only [↓reduceIte]
            rw [evalGates_getD_lt gs ws0 cTrue (by omega), hctv]; simp
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
        have hScne : Sᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hc
          apply hSuniv
          rw [← compl_compl S, hc, Finset.compl_empty]
        by_cases hrS : r ∈ S
        · have hScL : Sᶜ ∈ L := (hLmem S hSF).2 hrS
          have hScSub : t.HasSubtree Sᶜ := htsub Sᶜ hScL hScne (hLsub Sᶜ hScL)
          cases pol
          · rcases hDownWire Sᶜ hScSub with ⟨w, hwlt, hwval⟩
            refine ⟨w, hwlt, ?_⟩
            intro ws0 coord hws0len _ _ hval
            rw [hwval ws0 coord hws0len hval]
            by_cases hc : coord ∈ S <;> simp [hc]
          · rcases hUpWire Sᶜ hScSub with ⟨w, hwlt, hwval⟩
            refine ⟨w, hwlt, ?_⟩
            intro ws0 coord hws0len _ _ hval
            rw [hwval ws0 coord hws0len hval]
            by_cases hc : coord ∈ S <;> simp [hc]
        · have hSL : S ∈ L := (hLmem S hSF).1 hrS
          have hSSub : t.HasSubtree S := htsub S hSL hSne (hLsub S hSL)
          cases pol
          · rcases hUpWire S hSSub with ⟨w, hwlt, hwval⟩
            refine ⟨w, hwlt, ?_⟩
            intro ws0 coord hws0len _ _ hval
            rw [hwval ws0 coord hws0len hval]
            by_cases hc : coord ∈ S <;> simp [hc]
          · rcases hDownWire S hSSub with ⟨w, hwlt, hwval⟩
            refine ⟨w, hwlt, ?_⟩
            intro ws0 coord hws0len _ _ hval
            rw [hwval ws0 coord hws0len hval]
            by_cases hc : coord ∈ S <;> simp [hc]
  · intro x
    by_cases hxr : x = r
    · subst hxr
      have hBsub : t.HasSubtree B := by rw [← htleaves]; exact BTree.hasSubtree_self t
      rcases hDownWire B hBsub with ⟨w, hwlt, hwval⟩
      refine ⟨w, hwlt, ?_⟩
      intro ws0 coord hws0len hval
      rw [hwval ws0 coord hws0len hval]
      by_cases hc : coord = r <;> simp [B, hc]
    · have hxB : x ∈ t.leaves := by
        rw [htleaves]
        exact Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩
      have hxsub : t.HasSubtree {x} := BTree.hasSubtree_singleton t hxB
      rcases hUpWire {x} hxsub with ⟨w, hwlt, hwval⟩
      refine ⟨w, hwlt, ?_⟩
      intro ws0 coord hws0len hval
      rw [hwval ws0 coord hws0len hval]
      by_cases hc : coord = x <;> simp [hc]

lemma build_compatible_blocks {a : ℕ} (ha : 2 ≤ a) (k : ℕ)
    (F : Fin k → Finset (Finset (Fin a)))
    (hF : ∀ h : Fin k, ∀ S ∈ F h, ∀ T ∈ F h, CompPair S T)
    (inWire : Fin a → ℕ) (base cFalse cTrue : ℕ)
    (hin : ∀ x, inWire x < base) (hcf : cFalse < base) (hct : cTrue < base) :
    ∃ gs : List Gate,
      gs.length = k * (3 * a - 6) ∧
      AllMono2 gs ∧
      ReadsBackFrom base gs ∧
      (∀ (h : Fin k) (S : Finset (Fin a)), S ∈ F h → ∀ pol : Bool, ∃ w < base + gs.length,
        ∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
          ws0.getD cFalse false = false →
          ws0.getD cTrue false = true →
          (∀ x : Fin a, ws0.getD (inWire x) false = decide (coord = x)) →
          (evalGates gs ws0).getD w false = (decide (coord ∈ S) == pol)) ∧
      (0 < k → ∀ x : Fin a, ∃ w < base + gs.length,
        ∀ (ws0 : List Bool) (coord : Fin a), ws0.length = base →
          (∀ y : Fin a, ws0.getD (inWire y) false = decide (coord = y)) →
          (evalGates gs ws0).getD w false = !(decide (coord = x))) := by
  induction k generalizing base with
  | zero =>
    refine ⟨[], by simp, allMono2_nil, readsBackFrom_nil base, ?_, ?_⟩
    · intro h; exact Fin.elim0 h
    · intro hk; omega
  | succ k' ih =>
    let F' : Fin k' → Finset (Finset (Fin a)) := fun h => F h.castSucc
    have hF' : ∀ h : Fin k', ∀ S ∈ F' h, ∀ T ∈ F' h, CompPair S T :=
      fun h => hF h.castSucc
    rcases ih F' hF' base hin hcf hct with
      ⟨gs1, hlen1, hmono1, hrb1, hcov1, hneg1⟩
    let lastIdx : Fin (k' + 1) := Fin.last k'
    rcases build_compatible_block ha (F lastIdx) (hF lastIdx) inWire (base + gs1.length)
      cFalse cTrue
      (fun x => Nat.lt_of_lt_of_le (hin x) (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le hcf (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le hct (Nat.le_add_right _ _)) with
      ⟨gs2, hlen2, hmono2, hrb2, hcov2, hneg2⟩
    refine ⟨gs1 ++ gs2, ?_, allMono2_append hmono1 hmono2, readsBackFrom_append hrb1 hrb2, ?_, ?_⟩
    · simp [hlen1, hlen2, Nat.succ_mul]
    · intro h S hS pol
      refine Fin.lastCases ?_ ?_ h S hS
      · intro S hS
        rcases hcov2 S hS pol with ⟨w, hwlt, hwval⟩
        refine ⟨w, by simp; omega, ?_⟩
        intro ws0 coord hws0len hcfv hctv hval
        rw [evalGates_append]
        apply hwval (evalGates gs1 ws0) coord (by rw [evalGates_length, hws0len])
        · rw [evalGates_getD_lt gs1 ws0 cFalse (by omega)]; exact hcfv
        · rw [evalGates_getD_lt gs1 ws0 cTrue (by omega)]; exact hctv
        · intro x
          have hinx := hin x
          rw [evalGates_getD_lt gs1 ws0 (inWire x) (by omega)]
          exact hval x
      · intro h' S hS
        rcases hcov1 h' S hS pol with ⟨w, hwlt, hwval⟩
        refine ⟨w, by simp; omega, ?_⟩
        intro ws0 coord hws0len hcfv hctv hval
        rw [evalGates_append_getD_lt gs1 gs2 ws0 w (by omega)]
        exact hwval ws0 coord hws0len hcfv hctv hval
    · intro _ x
      rcases hneg2 x with ⟨w, hwlt, hwval⟩
      refine ⟨w, by simp; omega, ?_⟩
      intro ws0 coord hws0len hval
      rw [evalGates_append]
      apply hwval (evalGates gs1 ws0) coord (by rw [evalGates_length, hws0len])
      intro y
      have hiny := hin y
      rw [evalGates_getD_lt gs1 ws0 (inWire y) (by omega)]
      exact hval y

lemma main_proof
    (n m d e : Nat) (A : Fin n → Fin m → Bool)
    (C : Circuit)
    (X : Fin d → Finset (Finset (Fin n))) (Y : Fin e → Finset (Finset (Fin m)))
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hd : 0 < d) (he : 0 < e)
    (hfan : FanInTwo C) (hrbC : ReadsBack (n + m) C)
    (hout : C.output < n + m + C.size) (hrep : Represents A C)
    (hX : ∀ h : Fin d, ∀ S ∈ X h, ∀ T ∈ X h, CompPair S T)
    (hY : ∀ h : Fin e, ∀ S ∈ Y h, ∀ T ∈ Y h, CompPair S T)
    (cut : Finset (Fin C.size)) (need : Nat → Bool → Bool)
    (hcut : ∀ i ∈ cut,
      (∃ h : Fin d, ∃ S ∈ X h, ∃ pol : Bool, ∀ (u : Fin n) (v : Fin m),
        (C.wires (oneEach u v)).getD (n + m + i.val) false = (decide (u ∈ S) == pol)) ∨
      (∃ h : Fin e, ∃ T ∈ Y h, ∃ pol : Bool, ∀ (u : Fin n) (v : Fin m),
        (C.wires (oneEach u v)).getD (n + m + i.val) false = (decide (v ∈ T) == pol)))
    (hneedOut : need C.output true = true)
    (hneedStep : ∀ (i : Fin C.size), i ∉ cut → ∀ s : Bool, need (n + m + i.val) s = true →
      (((gateAt C i.val).op = GateOp.not →
          ∀ w ∈ (gateAt C i.val).inputs.take 1, need w (!s) = true) ∧
       ((gateAt C i.val).op ≠ GateOp.not →
          ∀ w ∈ (gateAt C i.val).inputs, need w s = true))) :
    ∃ D : Circuit,
      Monotone2 D ∧ ReadsBack (n + m) D ∧
      D.output < n + m + D.size ∧ Represents A D ∧
      D.size ≤ {z : Fin C.size × Bool |
        z.1 ∉ cut ∧ (gateAt C z.1.val).op ≠ GateOp.not ∧
        need (n + m + z.1.val) z.2 = true}.ncard + d * (3 * n - 6) + e * (3 * m - 6) + 2 := by
  classical

  let initGates : List Gate := [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]
  let cFalse : ℕ := n + m
  let cTrue : ℕ := n + m + 1
  have hinit_len : initGates.length = 2 := rfl
  have hinit_mono : AllMono2 initGates := by
    apply allMono2_cons ⟨by simp, by simp⟩
    apply allMono2_cons ⟨by simp, by simp⟩
    exact allMono2_nil
  have hinit_rb : ReadsBackFrom (n + m) initGates := by
    apply readsBackFrom_cons (fun _ hi => by cases hi)
    apply readsBackFrom_cons (fun _ hi => by cases hi)
    exact readsBackFrom_nil _
  have hinit_cf : ∀ (u : Fin n) (v : Fin m),
      (evalGates initGates (oneEach u v)).getD cFalse false = false := by
    intro u v
    have h1 : evalGates initGates (oneEach u v) = oneEach u v ++ [false, true] := by
      simp [initGates, evalGates, GateOp.eval]
    rw [h1, getD_append_right _ _ _ _ (by rw [oneEach_length])]
    have hsub : cFalse - (oneEach u v).length = 0 := by rw [oneEach_length]; omega
    rw [hsub]; rfl
  have hinit_ct : ∀ (u : Fin n) (v : Fin m),
      (evalGates initGates (oneEach u v)).getD cTrue false = true := by
    intro u v
    have h1 : evalGates initGates (oneEach u v) = oneEach u v ++ [false, true] := by
      simp [initGates, evalGates, GateOp.eval]
    rw [h1, getD_append_right _ _ _ _ (by rw [oneEach_length]; omega)]
    have hsub : cTrue - (oneEach u v).length = 1 := by rw [oneEach_length]; omega
    rw [hsub]; rfl

  let inRow : Fin n → ℕ := fun u => u.val
  rcases build_compatible_blocks hn d X hX inRow (n + m + 2) cFalse cTrue
      (fun u => by simp [inRow]; omega) (by omega) (by omega) with
    ⟨gsX, hgsX_len, hgsX_mono, hgsX_rb, hgsX_cov, hgsX_neg⟩

  let inCol : Fin m → ℕ := fun v => n + v.val
  rcases build_compatible_blocks hm e Y hY inCol (n + m + 2 + gsX.length) cFalse cTrue
      (fun v => by simp [inCol]; omega) (by omega) (by omega) with
    ⟨gsY, hgsY_len, hgsY_mono, hgsY_rb, hgsY_cov, hgsY_neg⟩

  let base1 : List Gate := initGates ++ gsX ++ gsY
  have hbase1_len : base1.length = 2 + d * (3 * n - 6) + e * (3 * m - 6) := by
    simp only [base1, List.length_append, hinit_len, hgsX_len, hgsY_len]
  have hbase1_mono : AllMono2 base1 :=
    allMono2_append (allMono2_append hinit_mono hgsX_mono) hgsY_mono
  have hbase1_rb : ReadsBackFrom (n + m) base1 := by
    apply readsBackFrom_append
    · exact readsBackFrom_append hinit_rb (by simpa [hinit_len] using hgsX_rb)
    · simpa [hinit_len, Nat.add_assoc] using hgsY_rb

  have hnegRow_ex : ∀ x : Fin n, ∃ w < n + m + base1.length,
      ∀ (u : Fin n) (v : Fin m),
        (evalGates base1 (oneEach u v)).getD w false = !(decide (u = x)) := by
    intro x
    rcases hgsX_neg hd x with ⟨w, hwlt, hwval⟩
    refine ⟨w, by simp [base1, hinit_len]; omega, ?_⟩
    intro u v
    rw [show evalGates base1 (oneEach u v) = evalGates ((initGates ++ gsX) ++ gsY) (oneEach u v) from rfl]
    rw [evalGates_append_getD_lt (initGates ++ gsX) gsY (oneEach u v) w
      (by rw [oneEach_length]; simp [hinit_len]; omega)]
    rw [evalGates_append]
    apply hwval (evalGates initGates (oneEach u v)) u
      (by rw [evalGates_length, oneEach_length, hinit_len])
    intro y
    rw [evalGates_getD_lt initGates (oneEach u v) y.val (by rw [oneEach_length]; omega)]
    exact oneEach_getD_left u v y.val y.isLt
  have hnegCol_ex : ∀ y : Fin m, ∃ w < n + m + base1.length,
      ∀ (u : Fin n) (v : Fin m),
        (evalGates base1 (oneEach u v)).getD w false = !(decide (v = y)) := by
    intro y
    rcases hgsY_neg he y with ⟨w, hwlt, hwval⟩
    refine ⟨w, by simp [base1, hinit_len]; omega, ?_⟩
    intro u v
    rw [show evalGates base1 (oneEach u v) = evalGates gsY (evalGates (initGates ++ gsX) (oneEach u v)) by
      simp [base1, evalGates_append]]
    apply hwval (evalGates (initGates ++ gsX) (oneEach u v)) v
      (by rw [evalGates_length, oneEach_length]; simp [hinit_len]; omega)
    intro z
    rw [evalGates_getD_lt (initGates ++ gsX) (oneEach u v) (n + z.val)
      (by rw [oneEach_length]; omega)]
    rw [oneEach_getD_right u v (n + z.val) (by omega) (by omega)]
    congr 1; ext; simp
  let negRow : Fin n → ℕ := fun x => Classical.choose (hnegRow_ex x)
  let negCol : Fin m → ℕ := fun y => Classical.choose (hnegCol_ex y)
  have hnegRow_spec : ∀ x : Fin n, negRow x < n + m + base1.length ∧
      ∀ (u : Fin n) (v : Fin m),
        (evalGates base1 (oneEach u v)).getD (negRow x) false = !(decide (u = x)) :=
    fun x => Classical.choose_spec (hnegRow_ex x)
  have hnegCol_spec : ∀ y : Fin m, negCol y < n + m + base1.length ∧
      ∀ (u : Fin n) (v : Fin m),
        (evalGates base1 (oneEach u v)).getD (negCol y) false = !(decide (v = y)) :=
    fun y => Classical.choose_spec (hnegCol_ex y)

  have hcut_wire_ex : ∀ i ∈ cut, ∀ s : Bool, ∃ w < n + m + base1.length,
      ∀ (u : Fin n) (v : Fin m),
        (evalGates base1 (oneEach u v)).getD w false =
          ((C.wires (oneEach u v)).getD (n + m + i.val) false == s) := by
    intro i hi s
    rcases hcut i hi with ⟨h, S, hS, pol, hval⟩ | ⟨h, T, hT, pol, hval⟩
    · rcases hgsX_cov h S hS (pol == s) with ⟨w, hwlt, hwval⟩
      refine ⟨w, by simp [base1, hinit_len]; omega, ?_⟩
      intro u v
      rw [hval u v]
      have hbeq : ((decide (u ∈ S) == pol) == s) = (decide (u ∈ S) == (pol == s)) := by
        cases decide (u ∈ S) <;> cases pol <;> cases s <;> rfl
      rw [hbeq]
      rw [show evalGates base1 (oneEach u v) = evalGates ((initGates ++ gsX) ++ gsY) (oneEach u v) from rfl]
      rw [evalGates_append_getD_lt (initGates ++ gsX) gsY (oneEach u v) w
        (by rw [oneEach_length]; simp [hinit_len]; omega)]
      rw [evalGates_append]
      apply hwval (evalGates initGates (oneEach u v)) u
        (by rw [evalGates_length, oneEach_length, hinit_len])
        (hinit_cf u v) (hinit_ct u v)
      intro x
      rw [evalGates_getD_lt initGates (oneEach u v) x.val (by rw [oneEach_length]; omega)]
      exact oneEach_getD_left u v x.val x.isLt
    · rcases hgsY_cov h T hT (pol == s) with ⟨w, hwlt, hwval⟩
      refine ⟨w, by simp [base1, hinit_len]; omega, ?_⟩
      intro u v
      rw [hval u v]
      have hbeq : ((decide (v ∈ T) == pol) == s) = (decide (v ∈ T) == (pol == s)) := by
        cases decide (v ∈ T) <;> cases pol <;> cases s <;> rfl
      rw [hbeq]
      rw [show evalGates base1 (oneEach u v) = evalGates gsY (evalGates (initGates ++ gsX) (oneEach u v)) by
        simp [base1, evalGates_append]]
      apply hwval (evalGates (initGates ++ gsX) (oneEach u v)) v
        (by rw [evalGates_length, oneEach_length]; simp [hinit_len]; omega)
      · rw [evalGates_append, evalGates_getD_lt gsX (evalGates initGates (oneEach u v)) cFalse
          (by rw [evalGates_length, oneEach_length, hinit_len]; omega)]
        exact hinit_cf u v
      · rw [evalGates_append, evalGates_getD_lt gsX (evalGates initGates (oneEach u v)) cTrue
          (by rw [evalGates_length, oneEach_length, hinit_len]; omega)]
        exact hinit_ct u v
      · intro z
        rw [evalGates_getD_lt (initGates ++ gsX) (oneEach u v) (n + z.val)
          (by rw [oneEach_length]; omega)]
        rw [oneEach_getD_right u v (n + z.val) (by omega) (by omega)]
        congr 1; ext; simp

  let Qset : ℕ → Finset (Fin C.size × Bool) := fun k =>
    Finset.univ.filter (fun z : Fin C.size × Bool =>
      z.1.val < k ∧ z.1 ∉ cut ∧ (gateAt C z.1.val).op ≠ GateOp.not ∧
      need (n + m + z.1.val) z.2 = true)
  have hfold : ∀ k ≤ C.size, ∃ (extra : List Gate) (M : ℕ → Bool → ℕ),
      extra.length = (Qset k).card ∧
      AllMono2 (base1 ++ extra) ∧
      ReadsBackFrom (n + m) (base1 ++ extra) ∧
      (∀ w < n + m + k, ∀ s : Bool, need w s = true →
        M w s < n + m + (base1 ++ extra).length ∧
        ∀ (u : Fin n) (v : Fin m),
          (evalGates (base1 ++ extra) (oneEach u v)).getD (M w s) false =
            ((C.wires (oneEach u v)).getD w false == s)) := by
    intro k
    induction k with
    | zero =>
      intro _
      let M0 : ℕ → Bool → ℕ := fun w s =>
        if hw1 : w < n then
          if s then w else negRow ⟨w, hw1⟩
        else if hw2 : w < n + m then
          if s then w else negCol ⟨w - n, by omega⟩
        else 0
      refine ⟨[], M0, ?_, by simpa using hbase1_mono, by simpa using hbase1_rb, ?_⟩
      · simp [Qset]
      · intro w hw s _
        have hlt_nm : w < n + m := by omega
        by_cases hw1 : w < n
        · cases s
          · refine ⟨by simp [M0, hw1]; exact (hnegRow_spec ⟨w, hw1⟩).1, ?_⟩
            intro u v
            simp only [M0, hw1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            rw [(hnegRow_spec ⟨w, hw1⟩).2 u v]
            change (!(decide (u = ⟨w, hw1⟩))) =
              ((evalGates C.gates (oneEach u v)).getD w false == false)
            rw [evalGates_getD_lt C.gates (oneEach u v) w (by rw [oneEach_length]; omega)]
            rw [oneEach_getD_left u v w hw1]
            cases decide (u = ⟨w, hw1⟩) <;> rfl
          · refine ⟨by simp [M0, hw1]; omega, ?_⟩
            intro u v
            simp only [M0, hw1, ↓reduceDIte, ↓reduceIte, List.append_nil]
            rw [evalGates_getD_lt base1 (oneEach u v) w (by rw [oneEach_length]; omega)]
            change (oneEach u v).getD w false =
              ((evalGates C.gates (oneEach u v)).getD w false == true)
            rw [evalGates_getD_lt C.gates (oneEach u v) w (by rw [oneEach_length]; omega)]
            simp
        · cases s
          · refine ⟨by simp [M0, hw1, hlt_nm]; exact (hnegCol_spec ⟨w - n, by omega⟩).1, ?_⟩
            intro u v
            simp only [M0, hw1, hlt_nm, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            rw [(hnegCol_spec ⟨w - n, by omega⟩).2 u v]
            change (!(decide (v = ⟨w - n, by omega⟩))) =
              ((evalGates C.gates (oneEach u v)).getD w false == false)
            rw [evalGates_getD_lt C.gates (oneEach u v) w (by rw [oneEach_length]; omega)]
            rw [oneEach_getD_right u v w (by omega) hlt_nm]
            cases decide (v = ⟨w - n, by omega⟩) <;> rfl
          · refine ⟨by simp [M0, hw1, hlt_nm]; omega, ?_⟩
            intro u v
            simp only [M0, hw1, hlt_nm, ↓reduceDIte, ↓reduceIte, List.append_nil]
            rw [evalGates_getD_lt base1 (oneEach u v) w (by rw [oneEach_length]; omega)]
            change (oneEach u v).getD w false =
              ((evalGates C.gates (oneEach u v)).getD w false == true)
            rw [evalGates_getD_lt C.gates (oneEach u v) w (by rw [oneEach_length]; omega)]
            simp
    | succ k' ih =>
      intro hk'
      rcases ih (by omega) with ⟨extra, M, hlen_ex, hmono_ex, hrb_ex, hinv⟩
      let idx : Fin C.size := ⟨k', hk'⟩
      let g : Gate := gateAt C k'
      let w_idx : ℕ := n + m + k'
      have hQstep : (Qset (k' + 1)).card = (Qset k').card +
          (if idx ∉ cut ∧ g.op ≠ GateOp.not ∧ need w_idx true = true then 1 else 0) +
          (if idx ∉ cut ∧ g.op ≠ GateOp.not ∧ need w_idx false = true then 1 else 0) := by
        let S_new : Finset (Fin C.size × Bool) :=
          ({(idx, true), (idx, false)} : Finset (Fin C.size × Bool)).filter
            (fun z => z.1 ∉ cut ∧ (gateAt C z.1.val).op ≠ GateOp.not ∧
              need (n + m + z.1.val) z.2 = true)
        have hdisj : Disjoint (Qset k') S_new := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have h1 := (Finset.mem_filter.mp hz1).2.1
          have h2 := (Finset.mem_filter.mp hz2).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl <;> simp [idx] at h1
        have hunion : Qset (k' + 1) = Qset k' ∪ S_new := by
          ext z
          simp only [Qset, S_new, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨hlt, h1, h2, h3⟩
            by_cases hlt' : z.1.val < k'
            · exact Or.inl ⟨hlt', h1, h2, h3⟩
            · right
              have heq : z.1 = idx := by ext; simp [idx]; omega
              cases hz2 : z.2
              · rw [hz2] at h3
                exact ⟨Or.inr (Prod.ext heq hz2), h1, h2, by simpa [hz2] using h3⟩
              · rw [hz2] at h3
                exact ⟨Or.inl (Prod.ext heq hz2), h1, h2, by simpa [hz2] using h3⟩
          · rintro (⟨hlt, h1, h2, h3⟩ | ⟨heq, h1, h2, h3⟩)
            · exact ⟨by omega, h1, h2, h3⟩
            · rcases heq with rfl | rfl <;> exact ⟨by simp [idx], h1, h2, h3⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hSnew : S_new.card =
            (if idx ∉ cut ∧ g.op ≠ GateOp.not ∧ need w_idx true = true then 1 else 0) +
            (if idx ∉ cut ∧ g.op ≠ GateOp.not ∧ need w_idx false = true then 1 else 0) := by
          simp only [S_new, Finset.filter_insert, Finset.filter_singleton]
          by_cases hc : idx ∉ cut
          · by_cases ho : g.op ≠ GateOp.not
            · cases need (n + m + k') true <;> cases need (n + m + k') false <;>
                simp [g, idx, hc, ho]
            · simp [g, idx, hc, ho]
          · simp [idx, hc]
        omega

      have hC_widx : ∀ (u : Fin n) (v : Fin m),
          (C.wires (oneEach u v)).getD w_idx false =
            g.op.eval (g.inputs.map fun w => (C.wires (oneEach u v)).getD w false) := by
        intro u v
        have hrbC' : ReadsBackFrom (oneEach u v).length C.gates := by
          rw [oneEach_length]
          exact hrbC
        have h := evalGates_getD_gate C.gates (oneEach u v) hrbC' k' hk'
        rw [oneEach_length] at h
        exact h

      by_cases hcut_idx : idx ∈ cut
      ·
        have hQeq : (Qset (k' + 1)).card = (Qset k').card := by
          rw [hQstep]; simp [hcut_idx]
        let M' : ℕ → Bool → ℕ := fun w s =>
          if w = w_idx then Classical.choose (hcut_wire_ex idx hcut_idx s) else M w s
        refine ⟨extra, M', by omega, hmono_ex, hrb_ex, ?_⟩
        intro w hw s hneed
        by_cases hweq : w = w_idx
        · subst hweq
          have hspec := Classical.choose_spec (hcut_wire_ex idx hcut_idx s)
          refine ⟨?_, ?_⟩
          · simp only [M', ↓reduceIte, List.length_append]
            have := hspec.1
            omega
          · intro u v
            simp only [M', ↓reduceIte]
            rw [evalGates_append_getD_lt base1 extra (oneEach u v) _ (by rw [oneEach_length]; exact hspec.1)]
            exact hspec.2 u v
        · simp only [M', hweq, ↓reduceIte]
          exact hinv w (by omega) s hneed
      ·
        by_cases hnot : g.op = GateOp.not
        ·
          have hQeq : (Qset (k' + 1)).card = (Qset k').card := by
            rw [hQstep]; simp [hnot]
          cases hgin : g.inputs with
          | nil =>
            let M' : ℕ → Bool → ℕ := fun w s =>
              if w = w_idx then (if s then cTrue else cFalse) else M w s
            refine ⟨extra, M', by omega, hmono_ex, hrb_ex, ?_⟩
            intro w hw s hneed
            by_cases hweq : w = w_idx
            · subst hweq
              refine ⟨?_, ?_⟩
              · cases s
                · simp [M', cFalse, base1, hinit_len]
                · simp [M', cTrue, base1, hinit_len]; omega
              · intro u v
                have hCv : (C.wires (oneEach u v)).getD w_idx false = true := by
                  rw [hC_widx u v, hnot, hgin]; rfl
                rw [hCv]
                cases s
                · simp only [M', ↓reduceIte, Bool.false_eq_true]
                  rw [evalGates_append_getD_lt base1 extra (oneEach u v) cFalse
                    (by rw [oneEach_length]; simp [base1, hinit_len]; omega)]
                  rw [show evalGates base1 (oneEach u v) =
                    evalGates (initGates ++ (gsX ++ gsY)) (oneEach u v) by simp [base1, List.append_assoc]]
                  rw [evalGates_append_getD_lt initGates (gsX ++ gsY) (oneEach u v) cFalse
                    (by rw [oneEach_length, hinit_len]; omega)]
                  rw [hinit_cf u v]; rfl
                · simp only [M', ↓reduceIte]
                  rw [evalGates_append_getD_lt base1 extra (oneEach u v) cTrue
                    (by rw [oneEach_length]; simp [base1, hinit_len]; omega)]
                  rw [show evalGates base1 (oneEach u v) =
                    evalGates (initGates ++ (gsX ++ gsY)) (oneEach u v) by simp [base1, List.append_assoc]]
                  rw [evalGates_append_getD_lt initGates (gsX ++ gsY) (oneEach u v) cTrue
                    (by rw [oneEach_length, hinit_len]; omega)]
                  rw [hinit_ct u v]; rfl
            · simp only [M', hweq, ↓reduceIte]
              exact hinv w (by omega) s hneed
          | cons w0 ws =>
            let M' : ℕ → Bool → ℕ := fun w s =>
              if w = w_idx then M w0 (!s) else M w s
            refine ⟨extra, M', by omega, hmono_ex, hrb_ex, ?_⟩
            intro w hw s hneed
            by_cases hweq : w = w_idx
            · subst hweq
              have hw0_lt : w0 < n + m + k' :=
                hrbC k' hk' w0 (by rw [show gateAt C k' = g from rfl, hgin]; simp)
              have hw0_need : need w0 (!s) = true :=
                (hneedStep idx hcut_idx s hneed).1 hnot w0 (by
                  rw [show gateAt C idx.val = g from rfl, hgin]; simp)
              rcases hinv w0 hw0_lt (!s) hw0_need with ⟨hlt0, hval0⟩
              refine ⟨by simp only [M', ↓reduceIte]; exact hlt0, ?_⟩
              intro u v
              simp only [M', ↓reduceIte]
              rw [hval0 u v, hC_widx u v, hnot, hgin]
              simp only [List.map_cons, GateOp.eval, List.headD_cons]
              cases (C.wires (oneEach u v)).getD w0 false <;> cases s <;> rfl
            · simp only [M', hweq, ↓reduceIte]
              exact hinv w (by omega) s hneed
        ·
          have hg_mem : g ∈ C.gates := by
            have hget : g = C.gates[k'] := by
              simp [g, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
            rw [hget]
            exact List.getElem_mem hk'
          have hfan_g := hfan g hg_mem
          have hgop_ao : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
            rcases hfan_g.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h hnot

          have hstepPol : ∀ (curExtra : List Gate) (s : Bool),
              AllMono2 (base1 ++ curExtra) →
              ReadsBackFrom (n + m) (base1 ++ curExtra) →
              (∀ w < n + m + k', ∀ b : Bool, need w b = true →
                M w b < n + m + (base1 ++ curExtra).length ∧
                ∀ (u : Fin n) (v : Fin m),
                  (evalGates (base1 ++ curExtra) (oneEach u v)).getD (M w b) false =
                    ((C.wires (oneEach u v)).getD w false == b)) →
              ∃ (add : List Gate) (wOut : ℕ),
                add.length = (if need w_idx s = true then 1 else 0) ∧
                AllMono2 (base1 ++ curExtra ++ add) ∧
                ReadsBackFrom (n + m) (base1 ++ curExtra ++ add) ∧
                (need w_idx s = true →
                  wOut < n + m + (base1 ++ curExtra ++ add).length ∧
                  ∀ (u : Fin n) (v : Fin m),
                    (evalGates (base1 ++ curExtra ++ add) (oneEach u v)).getD wOut false =
                      ((C.wires (oneEach u v)).getD w_idx false == s)) := by
            intro curExtra s hmono_cur hrb_cur hinv_cur
            by_cases hns : need w_idx s = true
            · let newOp : GateOp := if s then g.op else dualOp g.op
              let newGate : Gate := ⟨newOp, g.inputs.map fun w => M w s⟩
              let wOut : ℕ := n + m + (base1 ++ curExtra).length
              have hnewOp_ao : newOp ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
                cases s
                · exact dualOp_mem hgop_ao
                · exact hgop_ao
              have hnewGate_mono : AllMono2 [newGate] := by
                apply allMono2_cons
                · exact ⟨hnewOp_ao, by simp [newGate, hfan_g.2]⟩
                · exact allMono2_nil
              have hnewGate_rb : ReadsBackFrom (n + m + (base1 ++ curExtra).length) [newGate] := by
                apply readsBackFrom_singleton
                intro i hi
                rcases List.mem_map.mp hi with ⟨w, hw, rfl⟩
                have hw_lt : w < n + m + k' := hrbC k' hk' w hw
                have hw_need : need w s = true := (hneedStep idx hcut_idx s hns).2 hnot w hw
                exact (hinv_cur w hw_lt s hw_need).1
              refine ⟨[newGate], wOut, by simp [hns],
                allMono2_append hmono_cur hnewGate_mono,
                readsBackFrom_append hrb_cur hnewGate_rb, ?_⟩
              intro _
              refine ⟨by simp [wOut], ?_⟩
              intro u v
              rw [evalGates_append, evalGates_singleton]
              have hlen_cur : (evalGates (base1 ++ curExtra) (oneEach u v)).length = wOut := by
                rw [evalGates_length, oneEach_length]
              rw [getD_append_right _ _ _ _ (by omega)]
              have hsub : wOut - (evalGates (base1 ++ curExtra) (oneEach u v)).length = 0 := by omega
              rw [hsub]
              simp only [List.getD_cons_zero, newGate, List.map_map]
              have hmap : (g.inputs.map ((fun i => (evalGates (base1 ++ curExtra) (oneEach u v)).getD i false) ∘
                  fun w => M w s)) =
                  (g.inputs.map fun w => (C.wires (oneEach u v)).getD w false).map fun b => b == s := by
                rw [List.map_map]
                apply List.map_congr_left
                intro w hw
                simp only [Function.comp_apply]
                have hw_lt : w < n + m + k' := hrbC k' hk' w hw
                have hw_need : need w s = true := (hneedStep idx hcut_idx s hns).2 hnot w hw
                exact (hinv_cur w hw_lt s hw_need).2 u v
              rw [hmap, eval_dualOp hgop_ao s, hC_widx u v]
            · refine ⟨[], 0, by simp [hns], by simpa using hmono_cur, by simpa using hrb_cur, ?_⟩
              intro h; exact absurd h hns

          rcases hstepPol extra true hmono_ex hrb_ex hinv with
            ⟨addT, wT, haddT_len, hmonoT, hrbT, hTspec⟩
          have hinvT : ∀ w < n + m + k', ∀ b : Bool, need w b = true →
              M w b < n + m + (base1 ++ (extra ++ addT)).length ∧
              ∀ (u : Fin n) (v : Fin m),
                (evalGates (base1 ++ (extra ++ addT)) (oneEach u v)).getD (M w b) false =
                  ((C.wires (oneEach u v)).getD w false == b) := by
            intro w hw b hnb
            rcases hinv w hw b hnb with ⟨hlt, hval⟩
            refine ⟨?_, ?_⟩
            · simp only [List.length_append] at hlt ⊢; omega
            · intro u v
              rw [← List.append_assoc, evalGates_append_getD_lt (base1 ++ extra) addT (oneEach u v)
                (M w b) (by rw [oneEach_length]; exact hlt)]
              exact hval u v
          rcases hstepPol (extra ++ addT) false
              (by simpa [List.append_assoc] using hmonoT)
              (by simpa [List.append_assoc] using hrbT)
              hinvT with
            ⟨addF, wF, haddF_len, hmonoF, hrbF, hFspec⟩
          let M' : ℕ → Bool → ℕ := fun w s =>
            if w = w_idx then (if s then wT else wF) else M w s
          refine ⟨extra ++ addT ++ addF, M', ?_, ?_, ?_, ?_⟩
          · rw [List.length_append, List.length_append, hlen_ex, haddT_len, haddF_len, hQstep]
            simp [hcut_idx, hnot]
          · simpa [List.append_assoc] using hmonoF
          · simpa [List.append_assoc] using hrbF
          · intro w hw s hneed
            by_cases hweq : w = w_idx
            · subst hweq
              cases s
              · rcases hFspec hneed with ⟨hltF, hvalF⟩
                refine ⟨by simp only [M', ↓reduceIte, Bool.false_eq_true]; simpa [List.append_assoc] using hltF, ?_⟩
                intro u v
                simp only [M', ↓reduceIte, Bool.false_eq_true]
                simpa [List.append_assoc] using hvalF u v
              · rcases hTspec hneed with ⟨hltT, hvalT⟩
                refine ⟨?_, ?_⟩
                · simp only [M', ↓reduceIte, List.length_append] at hltT ⊢; omega
                · intro u v
                  simp only [M', ↓reduceIte]
                  rw [show base1 ++ (extra ++ addT ++ addF) = (base1 ++ extra ++ addT) ++ addF by
                    simp [List.append_assoc]]
                  rw [evalGates_append_getD_lt (base1 ++ extra ++ addT) addF (oneEach u v) wT
                    (by rw [oneEach_length]; exact hltT)]
                  exact hvalT u v
            · simp only [M', hweq, ↓reduceIte]
              rcases hinv w (by omega) s hneed with ⟨hlt, hval⟩
              refine ⟨?_, ?_⟩
              · simp only [List.length_append] at hlt ⊢; omega
              · intro u v
                rw [show base1 ++ (extra ++ addT ++ addF) = (base1 ++ extra) ++ (addT ++ addF) by
                  simp [List.append_assoc]]
                rw [evalGates_append_getD_lt (base1 ++ extra) (addT ++ addF) (oneEach u v) (M w s)
                  (by rw [oneEach_length]; exact hlt)]
                exact hval u v

  rcases hfold C.size le_rfl with ⟨extra, M, hlen_ex, hmono_all, hrb_all, hinv_all⟩
  let D : Circuit := ⟨base1 ++ extra, M C.output true⟩
  have hQcard : (Qset C.size).card = {z : Fin C.size × Bool |
      z.1 ∉ cut ∧ (gateAt C z.1.val).op ≠ GateOp.not ∧
      need (n + m + z.1.val) z.2 = true}.ncard := by
    have hset : ((Qset C.size : Finset (Fin C.size × Bool)) : Set (Fin C.size × Bool)) =
        {z : Fin C.size × Bool |
          z.1 ∉ cut ∧ (gateAt C z.1.val).op ≠ GateOp.not ∧
          need (n + m + z.1.val) z.2 = true} := by
      ext z
      simp [Qset]
    rw [← hset, Set.ncard_coe_finset]
  rcases hinv_all C.output hout true hneedOut with ⟨hDout, hDeval⟩
  refine ⟨D, hmono_all, hrb_all, hDout, ?_, ?_⟩
  · intro u v
    change (evalGates (base1 ++ extra) (oneEach u v)).getD (M C.output true) false = A u v
    rw [hDeval u v]
    have hrep_uv := hrep u v
    change (C.wires (oneEach u v)).getD C.output false = A u v at hrep_uv
    rw [hrep_uv]
    cases A u v <;> rfl
  · change (base1 ++ extra).length ≤ _
    rw [List.length_append, hbase1_len, hlen_ex, hQcard]
    omega

end PEqualNP.Outside.L_lib_2220_aux

theorem PEqualNP.Outside.L_lib_2220 : (
  ∀ (n m d e : Nat) (A : Fin n → Fin m → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (X : Fin d → Finset (Finset (Fin n))) (Y : Fin e → Finset (Finset (Fin m))),
    2 ≤ n → 2 ≤ m → 0 < d → 0 < e →
    PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C →
    C.output < n+m+C.size → PEqualNP.Represents.Represents A C →
    let compatible := fun (a : Nat) (F : Finset (Finset (Fin a))) =>
      ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Finset.univ
    (∀ h : Fin d, compatible n (X h)) → (∀ h : Fin e, compatible m (Y h)) →
    let wire := fun (i : Fin C.size) => n+m+i.val
    let gate := fun (i : Fin C.size) => PEqualNP.MetaComplexity.NestedCover.gateAt C i.val
    let valAt := fun (i : Fin C.size) (u : Fin n) (v : Fin m) =>
      (C.wires (PEqualNP.Represents.oneEach u v)).getD (wire i) false
    ∀ (cut : Finset (Fin C.size)) (need : Nat → Bool → Bool),
      (∀ i ∈ cut,
        (∃ h : Fin d, ∃ S ∈ X h, ∃ pol : Bool, ∀ u v, valAt i u v = (decide (u ∈ S) == pol)) ∨
        (∃ h : Fin e, ∃ T ∈ Y h, ∃ pol : Bool, ∀ u v, valAt i u v = (decide (v ∈ T) == pol))) →
      need C.output true = true →
      (∀ (i : Fin C.size), i ∉ cut → ∀ s : Bool, need (wire i) s = true →
        (((gate i).op = PEqualNP.CircuitLowerBounds.GateOp.not →
           ∀ w ∈ (gate i).inputs.take 1, need w (!s) = true) ∧
         ((gate i).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not →
           ∀ w ∈ (gate i).inputs, need w s = true))) →
      let q := {z : Fin C.size × Bool |
        z.1 ∉ cut ∧ (gate z.1).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧
        need (wire z.1) z.2 = true}.ncard
      ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) D ∧
        D.output < n+m+D.size ∧ PEqualNP.Represents.Represents A D ∧
        D.size ≤ q + d*(3*n-6) + e*(3*m-6) + 2
  ) := by
  intro n m d e A C X Y hn hm hd he hfan hrbC hout hrep compatible hX hY wire gate valAt
    cut need hcut hneedOut hneedStep q
  exact PEqualNP.Outside.L_lib_2220_aux.main_proof n m d e A C X Y hn hm hd he hfan hrbC
    hout hrep hX hY cut need hcut hneedOut hneedStep
