import EvenSubdiv.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branching random walks, robust families, Turan's theorem, and hypergraph Ramsey

Implements Sections 2.1--2.3 of `certxiv:2612.00174` together with min-degree
pruning, concrete path and spider trees, tree-isomorphism invariance, Turan's
bound, and the finite hypergraph Ramsey theorem.
-/

namespace EvenSubdiv

open scoped BigOperators

/-! ## Section 1: Basic graph and host lemmas -/

/-- In a finite bipartite graph colored by `side : V → Bool`, the sum of degrees
on either side equals the number of edges. -/
lemma sum_degree_bip_side {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool)
    (hbip : ∀ u v, G.Adj u v → side u ≠ side v) (s : Bool) :
    ∑ v ∈ Finset.univ.filter fun v => side v = s, G.degree v = G.edgeFinset.card := by
  classical
  have hlhs : (∑ v ∈ Finset.univ.filter fun v => side v = s, G.degree v) =
      ((Finset.univ.filter fun v => side v = s).sigma fun v => G.neighborFinset v).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
  rw [hlhs]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset] at hp
    exact SimpleGraph.mem_edgeFinset.2 hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exfalso
      have := hbip p₁.1 p₁.2 hp₁.2
      rw [hp₁.1, h2, hp₂.1] at this
      exact this rfl
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      have hne := hbip u v huv
      by_cases hu : side u = s
      · exact ⟨⟨u, v⟩, by simp [hu, huv], rfl⟩
      · have hv : side v = s := by cases hsu : side u <;> cases hsv : side v <;> cases s <;> simp_all
        exact ⟨⟨v, u⟩, by simp [hv, huv.symm], Sym2.eq_swap⟩

/-- In a finite graph, erasing one vertex reduces the edge count by at most its degree. -/
lemma card_edgeFinset_le_erase_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S)
    [DecidableRel (G.induce (S : Set V)).Adj]
    [DecidableRel (G.induce ((S.erase v : Finset V) : Set V)).Adj] :
    (G.induce (S : Set V)).edgeFinset.card ≤
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card +
        (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
  classical
  let GS := G.induce (S : Set V)
  let GT := G.induce ((S.erase v : Finset V) : Set V)
  let inc : Finset (Sym2 S) := (GS.neighborFinset ⟨v, hv⟩).image fun w => s(⟨v, hv⟩, w)
  let f : (S.erase v : Finset V) ↪ S :=
    ⟨fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : S => z.1) h)⟩
  let stay : Finset (Sym2 S) := GT.edgeFinset.image (Sym2.map f)
  have hsub : GS.edgeFinset ⊆ stay ∪ inc := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : GS.Adj x y := SimpleGraph.mem_edgeFinset.1 he
      by_cases hx : x.1 = v
      · have hxe : x = ⟨v, hv⟩ := Subtype.ext hx
        subst hxe
        exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).2 hxy, rfl⟩)
      · by_cases hy : y.1 = v
        · have hye : y = ⟨v, hv⟩ := Subtype.ext hy
          subst hye
          exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm, Sym2.eq_swap⟩)
        · refine Finset.mem_union_left _ (Finset.mem_image.2
            ⟨s(⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩, ⟨y.1, Finset.mem_erase.2 ⟨hy, y.2⟩⟩), ?_, ?_⟩)
          · exact SimpleGraph.mem_edgeFinset.2 hxy
          · rfl
  calc GS.edgeFinset.card
      ≤ (stay ∪ inc).card := Finset.card_le_card hsub
    _ ≤ stay.card + inc.card := Finset.card_union_le _ _
    _ ≤ GT.edgeFinset.card + (GS.neighborFinset ⟨v, hv⟩).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = GT.edgeFinset.card + GS.degree ⟨v, hv⟩ := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]

namespace Host

lemma sideMin_pos (H : Host) (s : Bool) : 0 < H.sideMin s := by
  cases s <;> simp [sideMin, H.ha, H.hb]

lemma b_le_sideMin (H : Host) (s : Bool) : H.b ≤ H.sideMin s := by
  cases s <;> simp [sideMin, H.hba]

lemma sideMin_le_degR (H : Host) (v : H.V) : H.sideMin (H.side v) ≤ H.degR v := by
  cases hs : H.side v
  · exact H.minDegLeft v hs
  · exact H.minDegRight v hs

lemma b_le_degR (H : Host) (v : H.V) : H.b ≤ H.degR v :=
  (H.b_le_sideMin _).trans (H.sideMin_le_degR v)

lemma degR_pos (H : Host) (v : H.V) : 0 < H.degR v :=
  lt_of_lt_of_le H.hb (H.b_le_degR v)

lemma degR_ne_zero (H : Host) (v : H.V) : H.degR v ≠ 0 := (H.degR_pos v).ne'

lemma rho_pos (H : Host) (v : H.V) : 0 < H.rho v :=
  div_pos (H.sideMin_pos _) (H.degR_pos v)

lemma rho_nonneg (H : Host) (v : H.V) : 0 ≤ H.rho v := (H.rho_pos v).le

lemma rho_ne_zero (H : Host) (v : H.V) : H.rho v ≠ 0 := (H.rho_pos v).ne'

lemma rho_le_one (H : Host) (v : H.V) : H.rho v ≤ 1 :=
  (div_le_one (H.degR_pos v)).2 (H.sideMin_le_degR v)

lemma edgeCount_pos (H : Host) : 0 < H.edgeCount :=
  Nat.cast_pos.2 H.nonemptyEdges

lemma edgeCount_ne_zero (H : Host) : H.edgeCount ≠ 0 := H.edgeCount_pos.ne'

lemma sum_degR_side (H : Host) (s : Bool) :
    ∑ v ∈ Finset.univ.filter fun v : H.V => H.side v = s, H.degR v = H.edgeCount := by
  simp only [degR, edgeCount, ← Nat.cast_sum]
  exact_mod_cast sum_degree_bip_side H.graph H.side H.bip s

end Host

/-! ## Section 2: Minimum-degree pruning -/

/-- Repeatedly deleting vertices of degree below `a = E₀/(4m)` on the left and
`b = E₀/(4n)` on the right leaves an induced host graph with more than `E₀/2` edges. -/
theorem prune_bipartite {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (G₀ : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G₀.Adj]
    (hbip : IsBipAdj G₀) (hE₀ : 0 < G₀.edgeFinset.card) :
    ∃ H : Host,
      Nonempty (H.graph.Copy G₀) ∧
      H.a = (G₀.edgeFinset.card : ℝ) / (4 * m) ∧
      H.b = (G₀.edgeFinset.card : ℝ) / (4 * n) ∧
      (G₀.edgeFinset.card : ℝ) / 2 < H.edgeCount ∧
      H.b ≤ (m : ℝ) / 4 ∧
      (Finset.univ.filter fun v : H.V => H.side v = false).card ≤ m ∧
      (Finset.univ.filter fun v : H.V => H.side v = true).card ≤ n := by
  classical
  let E₀ : ℝ := (G₀.edgeFinset.card : ℝ)
  let a : ℝ := E₀ / (4 * m)
  let b : ℝ := E₀ / (4 * n)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (hm.trans hmn)
  have hE₀R : 0 < E₀ := Nat.cast_pos.2 hE₀
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hba : b ≤ a := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_left hE₀R.le (by positivity) (by gcongr)
  let thresh : Fin m ⊕ Fin n → ℝ := fun v => if v.isRight then b else a
  let budget : Finset (Fin m ⊕ Fin n) → ℝ := fun S => ∑ v ∈ Finset.univ \ S, thresh v
  have hbudget_univ : ∑ v : Fin m ⊕ Fin n, thresh v = E₀ / 2 := by
    rw [Fintype.sum_sum_type]
    simp only [thresh, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a, b]
    field_simp
    ring
  have hbudget_le : ∀ S, budget S ≤ E₀ / 2 := by
    intro S
    rw [← hbudget_univ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
      dsimp [thresh]; split_ifs <;> linarith
  let edgeS : Finset (Fin m ⊕ Fin n) → ℕ := fun S =>
    letI : DecidableRel (G₀.induce (S : Set _)).Adj := fun x y => inferInstance
    (G₀.induce (S : Set _)).edgeFinset.card
  have hstep : ∀ k (S : Finset (Fin m ⊕ Fin n)), S.card = k →
      E₀ - (edgeS S : ℝ) ≤ budget S →
      (S ≠ Finset.univ → E₀ - (edgeS S : ℝ) < budget S) →
      ∃ T : Finset (Fin m ⊕ Fin n),
        (∀ v (hv : v ∈ T), thresh v ≤ ((G₀.induce (T : Set _)).degree ⟨v, hv⟩ : ℝ)) ∧
        E₀ / 2 < (edgeS T : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro S hcard hle hlt
      have hSe : S = ∅ := Finset.card_eq_zero.1 hcard
      subst hSe
      have hne : (∅ : Finset (Fin m ⊕ Fin n)) ≠ Finset.univ := by
        intro h
        have : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
        exact Finset.notMem_empty this (h ▸ Finset.mem_univ this)
      have hedge0 : edgeS ∅ = 0 := by
        dsimp [edgeS]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x.1 x.2
      have h1 := hlt hne
      have h2 := hbudget_le ∅
      rw [hedge0, Nat.cast_zero] at h1
      linarith
    | succ k ih =>
      intro S hcard hle hlt
      by_cases hall : ∀ v (hv : v ∈ S), thresh v ≤ ((G₀.induce (S : Set _)).degree ⟨v, hv⟩ : ℝ)
      · refine ⟨S, hall, ?_⟩
        by_cases hu : S = Finset.univ
        · subst hu
          have h0 : budget Finset.univ = 0 := by simp [budget]
          linarith
        · have := hlt hu
          have := hbudget_le S
          linarith
      · push Not at hall
        obtain ⟨v, hv, hdeg⟩ := hall
        let S' := S.erase v
        have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hv, hcard]; rfl
        have hdiff : (edgeS S : ℝ) ≤ (edgeS S' : ℝ) + ((G₀.induce (S : Set _)).degree ⟨v, hv⟩ : ℝ) := by
          exact_mod_cast card_edgeFinset_le_erase_add_degree G₀ S v hv
        have hb' : budget S' = budget S + thresh v := by
          dsimp [budget, S']
          have heq : Finset.univ \ S.erase v = insert v (Finset.univ \ S) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
              Finset.mem_insert, true_and]; tauto
          rw [heq, Finset.sum_insert (by simp [hv]), add_comm]
        exact ih S' hS'card (by linarith) (fun _ => by linarith)
  have hedge_univ : edgeS Finset.univ = G₀.edgeFinset.card := by
    dsimp [edgeS]
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G₀.Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.1 he
        exact SimpleGraph.mem_edgeFinset.2 hxy
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G₀.Adj x y := SimpleGraph.mem_edgeFinset.1 he
        exact ⟨s(⟨x, Finset.mem_univ x⟩, ⟨y, Finset.mem_univ y⟩),
          SimpleGraph.mem_edgeFinset.2 hxy, rfl⟩
  obtain ⟨T, hTdeg, hTedge⟩ := hstep Finset.univ.card Finset.univ rfl
    (by simp [budget, hedge_univ, E₀]) (fun h => (h rfl).elim)
  have hE₀_le_mn : G₀.edgeFinset.card ≤ m * n := by
    have hb' : ∀ u v, G₀.Adj u v → u.isRight ≠ v.isRight := by
      intro u v huv
      have := hbip u v huv
      cases u <;> cases v <;> simp_all
    rw [← sum_degree_bip_side G₀ Sum.isRight hb' true]
    calc ∑ v ∈ Finset.univ.filter fun v : Fin m ⊕ Fin n => v.isRight = true, G₀.degree v
        ≤ ∑ _v ∈ Finset.univ.filter fun v : Fin m ⊕ Fin n => v.isRight = true, m := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvr : v.isRight = true := (Finset.mem_filter.1 hv).2
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          calc (G₀.neighborFinset v).card
              ≤ (Finset.univ.image (Sum.inl : Fin m → Fin m ⊕ Fin n)).card := by
                refine Finset.card_le_card fun u hu => ?_
                have := hb' v u ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)
                cases u with
                | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
                | inr j => simp_all
            _ ≤ m := Finset.card_image_le.trans (by simp)
      _ = (Finset.univ.filter fun v : Fin m ⊕ Fin n => v.isRight = true).card * m := by simp
      _ ≤ n * m := by
          refine Nat.mul_le_mul_right m ?_
          calc (Finset.univ.filter fun v : Fin m ⊕ Fin n => v.isRight = true).card
              ≤ (Finset.univ.image (Sum.inr : Fin n → Fin m ⊕ Fin n)).card := by
                refine Finset.card_le_card fun v hv => ?_
                cases v with
                | inl _ => simp at hv
                | inr j => exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
            _ ≤ n := Finset.card_image_le.trans (by simp)
      _ = m * n := Nat.mul_comm n m
  have hb_le : b ≤ (m : ℝ) / 4 := by
    dsimp [b, E₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (G₀.edgeFinset.card : ℝ) ≤ (m : ℝ) * n := by exact_mod_cast hE₀_le_mn
    nlinarith
  have hTpos : 0 < (G₀.induce (T : Set _)).edgeFinset.card := by
    have : (0 : ℝ) < (edgeS T : ℝ) := by linarith
    exact_mod_cast this
  let H : Host := {
    V := T
    graph := G₀.induce (T : Set _)
    decAdj := fun x y => inferInstance
    side := fun v => v.1.isRight
    bip := fun u v huv => by
      have := hbip u.1 v.1 huv
      cases h1 : u.1 <;> cases h2 : v.1 <;> simp_all
    a := a
    b := b
    ha := ha
    hb := hb
    hba := hba
    minDegLeft := fun v hv => by
      have := hTdeg v.1 v.2
      simp only [thresh, hv, Bool.false_eq_true, ↓reduceIte] at this
      convert this
    minDegRight := fun v hv => by
      have := hTdeg v.1 v.2
      simp only [thresh, hv, ↓reduceIte] at this
      convert this
    nonemptyEdges := by convert hTpos
  }
  refine ⟨H, ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩, rfl, rfl, ?_, hb_le, ?_, ?_⟩
  · simpa [Host.edgeCount, H, edgeS] using hTedge
  · refine Finset.card_le_card_of_injOn (fun v => match v.1 with | .inl i => i | .inr _ => ⟨0, hm⟩)
      (fun _ _ => Finset.mem_univ _) ?_ |>.trans (by simp)
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, H] at hx hy
    cases hx1 : x.1 with
    | inr _ => simp [hx1] at hx
    | inl i =>
      cases hy1 : y.1 with
      | inr _ => simp [hy1] at hy
      | inl j =>
        simp only [hx1, hy1] at heq
        exact Subtype.ext (by rw [hx1, hy1, heq])
  · refine Finset.card_le_card_of_injOn
      (fun v => match v.1 with | .inr j => j | .inl _ => ⟨0, hm.trans hmn⟩)
      (fun _ _ => Finset.mem_univ _) ?_ |>.trans (by simp)
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, H] at hx hy
    cases hx1 : x.1 with
    | inl _ => simp [hx1] at hx
    | inr i =>
      cases hy1 : y.1 with
      | inl _ => simp [hy1] at hy
      | inr j =>
        simp only [hx1, hy1] at heq
        exact Subtype.ext (by rw [hx1, hy1, heq])

/-! ## Section 3: Tree structure, subtree growth, and branch splitting -/

namespace BipTree

lemma nonempty (T : BipTree) : Nonempty T.V := T.isTree.connected.nonempty

lemma card_pos (T : BipTree) : 0 < Fintype.card T.V :=
  have := T.nonempty; Fintype.card_pos

lemma card_edgeFinset (T : BipTree) : T.graph.edgeFinset.card = T.edges := by
  have := T.isTree.card_edgeFinset
  dsimp [edges]
  omega

lemma sum_degree_side (T : BipTree) (s : Bool) :
    ∑ u ∈ Finset.univ.filter fun u : T.V => T.side u = s, T.graph.degree u = T.edges := by
  rw [sum_degree_bip_side T.graph T.side T.bip s, T.card_edgeFinset]

private lemma path_eq_of_acyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    {u v : V} (p q : G.Path u v) : p = q :=
  (h.subsingleton_path u v).elim p q

private lemma isPath_single {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (SimpleGraph.Walk.cons h .nil).IsPath :=
  SimpleGraph.Walk.IsPath.nil.cons (by simp [h.ne])

private lemma prod_zpow_eq {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

lemma countSide_add (T : BipTree) : T.countSide false + T.countSide true = Fintype.card T.V := by
  dsimp [countSide]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun u : T.V => T.side u = false)
  simpa using h

lemma edges_add_one (T : BipTree) : T.edges + 1 = Fintype.card T.V :=
  Nat.sub_add_cancel T.card_pos

lemma deg_pos_of_edges_pos (T : BipTree) (h : 0 < T.edges) (u : T.V) : 1 ≤ T.graph.degree u := by
  have hcard : 1 < Fintype.card T.V := by have := T.edges_add_one; omega
  have : Nontrivial T.V := Fintype.one_lt_card_iff_nontrivial.1 hcard
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨p⟩ := T.isTree.connected u v
  cases p with
  | nil => exact (hvu rfl).elim
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).2 hadj⟩

lemma not_isLeaf_iff (T : BipTree) (h : 0 < T.edges) {u : T.V} :
    ¬ T.IsLeaf u ↔ T.IsNonleaf u := by
  have := T.deg_pos_of_edges_pos h u
  dsimp [IsLeaf, IsNonleaf]
  omega

lemma exists_nonleaf (T : BipTree) (h : 2 ≤ T.edges) : ∃ u : T.V, T.IsNonleaf u := by
  by_contra hall
  push Not at hall
  have hsum : ∑ u : T.V, T.graph.degree u ≤ Fintype.card T.V := by
    calc ∑ u : T.V, T.graph.degree u
        ≤ ∑ _u : T.V, 1 := Finset.sum_le_sum fun u _ => by
          have := hall u; dsimp [IsNonleaf] at this; omega
      _ = Fintype.card T.V := by simp
  have h2 := T.graph.sum_degrees_eq_twice_card_edges
  rw [T.card_edgeFinset] at h2
  have := T.edges_add_one
  omega

lemma neighbor_not_isLeaf (T : BipTree) (h : 2 ≤ T.edges) {u z : T.V}
    (hu : T.IsLeaf u) (huz : T.graph.Adj u z) : ¬ T.IsLeaf z := by
  intro hz
  obtain ⟨z', _, hz'u⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hu
  obtain ⟨u', _, hu'u⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hz
  have hzu : z' = z := (hz'u z huz).symm
  have huz' : u' = u := (hu'u u huz.symm).symm
  have hsub : ∀ w : T.V, w = u ∨ w = z := by
    intro w
    obtain ⟨p⟩ := T.isTree.connected u w
    suffices ∀ {a b : T.V} (q : T.graph.Walk a b), a = u ∨ a = z → b = u ∨ b = z from
      this p (Or.inl rfl)
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih =>
      intro ha
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (hzu ▸ hz'u _ hadj)
      · exact Or.inl (huz' ▸ hu'u _ hadj)
  have hcard : Fintype.card T.V ≤ 2 := by
    calc Fintype.card T.V = (Finset.univ : Finset T.V).card := rfl
      _ ≤ ({u, z} : Finset T.V).card := Finset.card_le_card fun w _ => by simpa using hsub w
      _ ≤ 2 := Finset.card_le_two
  have := T.edges_add_one
  omega

lemma IsSubtree.nonempty {T : BipTree} {S : Finset T.V} (hS : T.IsSubtree S) : S.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := SimpleGraph.Connected.nonempty hS
  exact ⟨x, hx⟩

lemma isSubtree_singleton (T : BipTree) (u : T.V) : T.IsSubtree {u} := by
  have : Nonempty ({u} : Finset T.V) := ⟨⟨u, Finset.mem_singleton_self u⟩⟩
  refine ⟨fun x y => ?_⟩
  have hx : x.1 = u := Finset.mem_singleton.1 x.2
  have hy : y.1 = u := Finset.mem_singleton.1 y.2
  rw [Subtype.ext (hx.trans hy.symm)]

lemma isSubtree_univ (T : BipTree) : T.IsSubtree Finset.univ := by
  have : Nonempty (Finset.univ : Finset T.V) :=
    let ⟨u⟩ := T.nonempty; ⟨⟨u, Finset.mem_univ u⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := T.isTree.connected x.1 y.1
  exact ⟨p.induce (Finset.univ : Finset T.V) fun z _ => Finset.mem_univ z⟩

lemma isSubtree_erase_leaf (T : BipTree) {S : Finset T.V} (hS : T.IsSubtree S)
    {w : T.V} (hw : w ∈ S) (hleaf : (T.sub S hS).IsLeaf ⟨w, hw⟩) :
    T.IsSubtree (S.erase w) := by
  have hconn := hS.induce_compl_singleton_of_degree_eq_one hleaf
  let e : S.erase w ≃ ({(⟨w, hw⟩ : S)}ᶜ : Set S) := {
    toFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun h =>
      (Finset.mem_erase.1 x.2).1 (congrArg Subtype.val h)⟩
    invFun := fun x => ⟨x.1.1, Finset.mem_erase.2 ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hiso : (T.graph.induce ((S.erase w : Finset T.V) : Set T.V)) ≃g
      ((T.graph.induce (S : Set T.V)).induce ({(⟨w, hw⟩ : S)}ᶜ : Set S)) :=
    { e with map_rel_iff' := Iff.rfl }
  exact hiso.connected_iff.2 hconn

/-- In a tree, if `S` and `insert w S` (`w ∉ S`) are both connected, `w` has a unique neighbor
in `S`. -/
lemma existsUnique_adj_of_isSubtree_insert {T : BipTree} {S : Finset T.V} {w : T.V}
    (hw : w ∉ S) (hS : T.IsSubtree S) (hSw : T.IsSubtree (insert w S)) :
    ∃! p, p ∈ S ∧ T.graph.Adj w p := by
  obtain ⟨x, hxS⟩ := hS.nonempty
  obtain ⟨p⟩ := hSw.preconnected ⟨w, Finset.mem_insert_self w S⟩ ⟨x, Finset.mem_insert_of_mem hxS⟩
  have hex : ∃ q ∈ S, T.graph.Adj w q := by
    cases p with
    | nil => exact (hw hxS).elim
    | @cons _ y _ hadj _ =>
      have hyw : y.1 ≠ w := (show T.graph.Adj w y.1 from hadj).ne.symm
      exact ⟨y.1, (Finset.mem_insert.1 y.2).resolve_left hyw, hadj⟩
  obtain ⟨q, hqS, hqw⟩ := hex
  refine ⟨q, ⟨hqS, hqw⟩, fun r ⟨hrS, hrw⟩ => ?_⟩
  by_contra hrq
  obtain ⟨u, hu⟩ := hS.exists_isPath ⟨r, hrS⟩ ⟨q, hqS⟩
  let inc : T.graph.induce (S : Set T.V) →g T.graph := ⟨Subtype.val, fun h => h⟩
  let u' : T.graph.Walk r q := u.map inc
  have hu' : u'.IsPath := hu.map Subtype.val_injective
  have hwnot : w ∉ u'.support := by
    intro hmem
    dsimp [u'] at hmem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, _, rfl⟩ := hmem
    exact hw z.2
  have hp1 : (SimpleGraph.Walk.cons hrw u').IsPath := hu'.cons hwnot
  have hp2 : (SimpleGraph.Walk.cons hqw .nil).IsPath := isPath_single hqw
  have heq := congrArg (fun p : T.graph.Path w q => p.val.length)
    (path_eq_of_acyclic T.isTree.isAcyclic ⟨_, hp1⟩ ⟨_, hp2⟩)
  dsimp [u'] at heq
  rw [SimpleGraph.Walk.length_map] at heq
  have : u.length = 0 := by omega
  have : (⟨r, hrS⟩ : S) = ⟨q, hqS⟩ := SimpleGraph.Walk.eq_of_length_eq_zero this
  exact hrq (congrArg Subtype.val this)

/-- If `S ⊊ S'` are connected subtrees of `T`, some vertex of `S' \ S` is a leaf of `T[S']`. -/
lemma exists_leaf_mem_sdiff {T : BipTree} {S S' : Finset T.V}
    (hS : T.IsSubtree S) (hS' : T.IsSubtree S') (hsub : S ⊆ S') (hne : S ≠ S') :
    ∃ (w : T.V) (hw : w ∈ S' \ S), (T.sub S' hS').IsLeaf ⟨w, (Finset.mem_sdiff.1 hw).1⟩ := by
  classical
  have hne_sd : (S' \ S).Nonempty := Finset.sdiff_nonempty.2 fun h => hne (hsub.antisymm h)
  obtain ⟨x, hxS⟩ := hS.nonempty
  let T' := T.sub S' hS'
  let x' : S' := ⟨x, hsub hxS⟩
  let pathTo : S' → Σ' p : T'.graph.Walk x' x', True := fun _ => ⟨.nil, trivial⟩
  let _ := pathTo
  let plen : T.V → ℕ := fun y =>
    if hy : y ∈ S' then (Classical.choose (hS'.exists_isPath x' ⟨y, hy⟩)).length else 0
  have hplen_eq : ∀ (y' : S') (p : T'.graph.Walk x' y'), p.IsPath → plen y'.1 = p.length := by
    intro y' p hp
    simp only [plen, y'.2, ↓reduceDIte]
    have hq := Classical.choose_spec (hS'.exists_isPath x' y')
    exact congrArg (fun r : T'.graph.Path x' y' => r.val.length)
      (path_eq_of_acyclic T'.isTree.isAcyclic ⟨_, hq⟩ ⟨p, hp⟩)
  obtain ⟨w, hw_sd, hw_max⟩ := Finset.exists_max_image (S' \ S) plen hne_sd
  obtain ⟨hwS', hwS⟩ := Finset.mem_sdiff.1 hw_sd
  let w' : S' := ⟨w, hwS'⟩
  refine ⟨w, hw_sd, ?_⟩
  rw [IsLeaf, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  obtain ⟨p, hp⟩ := hS'.exists_isPath x' w'
  have hwx : w' ≠ x' := fun h => by
    have : w = x := congrArg Subtype.val h
    exact hwS (this ▸ hxS)
  have hpr : p.reverse.IsPath := hp.reverse
  have hpr_ne : ∀ (a b : S') (pr : T'.graph.Walk a b), a = w' → b = x' →
      pr.IsPath → pr.length = p.length → ∃ u' : S', T'.graph.Adj w' u' ∧
        ∀ z' : S', T'.graph.Adj w' z' → z' = u' := by
    rintro a b pr ha hb hpr hprlen
    cases pr with
    | nil => exact (hwx (ha.symm.trans hb)).elim
    | @cons _ u' _ hwu q =>
      subst ha; subst hb
      refine ⟨u', hwu, fun z' hwz => ?_⟩
      by_contra hzu
      have hzn : z' ∉ (SimpleGraph.Walk.cons hwu q).support := by
        intro hzmem
        have hzw : z' ≠ w' := hwz.ne.symm
        have hz_q : z' ∈ q.support := by simpa [hzw] using hzmem
        let tk := (SimpleGraph.Walk.cons hwu q).takeUntil z' hzmem
        have htk_p : tk.IsPath := hpr.takeUntil hzmem
        have h1 : (SimpleGraph.Walk.cons hwz .nil).IsPath := isPath_single hwz
        have heq := congrArg (fun r : T'.graph.Path w' z' => r.val)
          (path_eq_of_acyclic T'.isTree.isAcyclic ⟨tk, htk_p⟩ ⟨_, h1⟩)
        dsimp at heq
        have htk_eq : tk = SimpleGraph.Walk.cons hwu (q.takeUntil z' hz_q) := by
          dsimp [tk]; rw [SimpleGraph.Walk.takeUntil_cons hz_q hzw.symm]
        rw [htk_eq] at heq
        injection heq with _ hqtail
        have : u' = z' := by cases q.takeUntil z' hz_q <;> simp_all
        exact hzu this.symm
      have hpz : (SimpleGraph.Walk.cons hwz.symm (SimpleGraph.Walk.cons hwu q)).reverse.IsPath :=
        (hpr.cons hzn).reverse
      have hlen_z : plen z'.1 = plen w + 1 := by
        rw [hplen_eq z' _ hpz, hplen_eq w' p hp, SimpleGraph.Walk.length_reverse,
          SimpleGraph.Walk.length_cons, hprlen]
      by_cases hzS : z'.1 ∈ S
      · obtain ⟨r, hr⟩ := hS.exists_isPath ⟨x, hxS⟩ ⟨z'.1, hzS⟩
        let inc : T.graph.induce (S : Set T.V) →g T'.graph :=
          ⟨fun a => ⟨a.1, hsub a.2⟩, fun h => h⟩
        let r' : T'.graph.Walk x' z' := r.map inc
        have hr' : r'.IsPath := hr.map fun a b h => Subtype.ext (congrArg (fun c : S' => c.1) h)
        have heq : r' = (SimpleGraph.Walk.cons hwz.symm (SimpleGraph.Walk.cons hwu q)).reverse :=
          congrArg Subtype.val (path_eq_of_acyclic T'.isTree.isAcyclic ⟨r', hr'⟩ ⟨_, hpz⟩)
        have hwin : w' ∈ r'.support := by
          rw [heq, SimpleGraph.Walk.support_reverse, List.mem_reverse]; simp
        dsimp [r'] at hwin
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hwin
        obtain ⟨a, _, ha⟩ := hwin
        exact hwS ((show a.1 = w from congrArg Subtype.val ha) ▸ a.2)
      · have := hw_max z'.1 (Finset.mem_sdiff.2 ⟨z'.2, hzS⟩)
        omega
  exact hpr_ne w' x' p.reverse rfl rfl hpr p.length_reverse

/-- In a tree, if `S₁` and `S₂` are subtrees meeting only at `u`, no edge joins `S₁ \ {u}` to
`S₂ \ {u}`. -/
lemma not_adj_of_inter_singleton {T : BipTree} {S₁ S₂ : Finset T.V} {u v₁ v₂ : T.V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) (hint : S₁ ∩ S₂ = {u})
    (hv₁ : v₁ ∈ S₁) (hv₁u : v₁ ≠ u) (hv₂ : v₂ ∈ S₂) (hv₂u : v₂ ≠ u) :
    ¬ T.graph.Adj v₁ v₂ := by
  intro hadj
  have hu₁ : u ∈ S₁ := (Finset.mem_inter.1 (hint ▸ Finset.mem_singleton_self u)).1
  have hu₂ : u ∈ S₂ := (Finset.mem_inter.1 (hint ▸ Finset.mem_singleton_self u)).2
  obtain ⟨p₁, hp₁⟩ := h₁.exists_isPath ⟨v₁, hv₁⟩ ⟨u, hu₁⟩
  obtain ⟨p₂, hp₂⟩ := h₂.exists_isPath ⟨u, hu₂⟩ ⟨v₂, hv₂⟩
  let inc₁ : T.graph.induce (S₁ : Set T.V) →g T.graph := ⟨Subtype.val, fun h => h⟩
  let inc₂ : T.graph.induce (S₂ : Set T.V) →g T.graph := ⟨Subtype.val, fun h => h⟩
  let q₁ : T.graph.Walk v₁ u := p₁.map inc₁
  let q₂ : T.graph.Walk u v₂ := p₂.map inc₂
  have hq₁ : q₁.IsPath := hp₁.map Subtype.val_injective
  have hq₂ : q₂.IsPath := hp₂.map Subtype.val_injective
  have hdisj : ∀ z, z ∈ q₁.support → z ∈ q₂.support → z = u := by
    intro z h1 h2
    dsimp [q₁, q₂] at h1 h2
    rw [SimpleGraph.Walk.support_map, List.mem_map] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hab⟩ := h2
    exact Finset.mem_singleton.1 (hint ▸ Finset.mem_inter.2 ⟨a.2, hab ▸ b.2⟩)
  have hq12 : (q₁.append q₂).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hq₁.support_nodup, hq₂.support_nodup.tail, fun a ha b hb hab => ?_⟩
    subst hab
    have hq2h : q₂.support = u :: q₂.support.tail := (q₂.cons_tail_support).symm
    have hau : a = u := hdisj a ha (by rw [hq2h]; exact List.mem_cons_of_mem _ hb)
    subst hau
    have hnd2 := hq₂.support_nodup
    rw [hq2h, List.nodup_cons] at hnd2
    exact hnd2.1 hb
  have h1 : (SimpleGraph.Walk.cons hadj .nil).IsPath := isPath_single hadj
  have heq := congrArg (fun r : T.graph.Path v₁ v₂ => r.val.length)
    (path_eq_of_acyclic T.isTree.isAcyclic ⟨_, hq12⟩ ⟨_, h1⟩)
  dsimp [q₁, q₂] at heq
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map,
    SimpleGraph.Walk.length_map] at heq
  have hp1_pos : 0 < p₁.length := Nat.pos_of_ne_zero fun h =>
    hv₁u (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h))
  have hp2_pos : 0 < p₂.length := Nat.pos_of_ne_zero fun h =>
    hv₂u (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h)).symm
  omega

/-- Degree comparison for a one-vertex extension `insert w S` attached at `p ∈ S`. -/
lemma degree_sub_insert_self {T : BipTree} {S : Finset T.V} {w p : T.V}
    (hSw : T.IsSubtree (insert w S))
    (hp : p ∈ S) (hwp : T.graph.Adj w p) (huniq : ∀ q, q ∈ S ∧ T.graph.Adj w q → q = p) :
    (T.sub (insert w S) hSw).graph.degree ⟨w, Finset.mem_insert_self w S⟩ = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨p, Finset.mem_insert_of_mem hp⟩, hwp, fun q hq => Subtype.ext ?_⟩
  have hqw : q.1 ≠ w := (show T.graph.Adj w q.1 from hq).ne.symm
  exact huniq q.1 ⟨(Finset.mem_insert.1 q.2).resolve_left hqw, hq⟩

lemma degree_sub_eq_card_filter {T : BipTree} (S : Finset T.V) (hS : T.IsSubtree S) (a : S)
    [Fintype ↑((T.sub S hS).graph.neighborSet a)] :
    (T.sub S hS).graph.degree a = (S.filter fun y => T.graph.Adj a.1 y).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ => z.1)
    (fun z hz => Finset.mem_filter.2 ⟨z.2,
      (SimpleGraph.mem_neighborFinset (T.sub S hS).graph a z).1 hz⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => let ⟨hyS, hay⟩ := Finset.mem_filter.1 hy
      ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset (T.sub S hS).graph a ⟨y, hyS⟩).2 hay, rfl⟩)

lemma degree_sub_insert_of_mem {T : BipTree} {S : Finset T.V} {w p : T.V}
    (hw : w ∉ S) (hS : T.IsSubtree S) (hSw : T.IsSubtree (insert w S))
    (hwp : T.graph.Adj w p) (huniq : ∀ q, q ∈ S ∧ T.graph.Adj w q → q = p)
    (x : S) :
    (T.sub (insert w S) hSw).graph.degree ⟨x.1, Finset.mem_insert_of_mem x.2⟩ =
      (T.sub S hS).graph.degree x + if x.1 = p then 1 else 0 := by
  rw [degree_sub_eq_card_filter, degree_sub_eq_card_filter, Finset.filter_insert]
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem (by simp [hw])]
  · exact (h2 (huniq x.1 ⟨x.2, h1.symm⟩)).elim
  · exact (h1 (h2 ▸ hwp.symm)).elim
  · simp

lemma mem_branch_self (T : BipTree) (u w : T.V) : u ∈ T.branch u w :=
  T.mem_branch.2 (Or.inl rfl)

lemma adj_mem_branch (T : BipTree) {u w : T.V} (huw : T.graph.Adj u w) : w ∈ T.branch u w :=
  T.mem_branch.2 (Or.inr ⟨huw.ne.symm, huw.ne.symm, .refl _⟩)

lemma exists_branch_of_ne (T : BipTree) {u v : T.V} (hvu : v ≠ u) :
    ∃ w, T.graph.Adj u w ∧ v ∈ T.branch u w := by
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_isPath u v
  cases p with
  | nil => exact (hvu rfl).elim
  | @cons _ w _ huw q =>
    refine ⟨w, huw, T.mem_branch.2 (Or.inr ⟨hvu, huw.ne.symm, ?_⟩)⟩
    have hunot : u ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff huw q).1 hp |>.2
    exact ⟨(q.induce ({u}ᶜ : Set T.V) fun z hz => fun h => hunot (h ▸ hz)).reverse⟩

lemma branch_disjoint (T : BipTree) {u w₁ w₂ v : T.V}
    (hw₁ : T.graph.Adj u w₁) (hw₂ : T.graph.Adj u w₂) (hne : w₁ ≠ w₂)
    (hv₁ : v ∈ T.branch u w₁) (hv₂ : v ∈ T.branch u w₂) : v = u := by
  rcases T.mem_branch.1 hv₁ with rfl | ⟨hvu, _, hr₁⟩
  · rfl
  · rcases T.mem_branch.1 hv₂ with rfl | ⟨_, _, hr₂⟩
    · rfl
    · exfalso
      obtain ⟨p, hp⟩ := (hr₁.symm.trans hr₂).exists_isPath
      let inc : T.graph.induce ({u}ᶜ : Set T.V) →g T.graph := ⟨Subtype.val, fun h => h⟩
      let q : T.graph.Walk w₁ w₂ := p.map inc
      have hq : q.IsPath := hp.map Subtype.val_injective
      have hunot : u ∉ q.support := by
        intro hm
        dsimp [q] at hm
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
        obtain ⟨a, _, ha⟩ := hm; exact a.2 ha
      have h1 : (SimpleGraph.Walk.cons hw₁ q).IsPath := hq.cons hunot
      have h2 : (SimpleGraph.Walk.cons hw₂ .nil).IsPath := isPath_single hw₂
      have heq := congrArg (fun r : T.graph.Path u w₂ => r.val.length)
        (path_eq_of_acyclic T.isTree.isAcyclic ⟨_, h1⟩ ⟨_, h2⟩)
      dsimp [q] at heq
      rw [SimpleGraph.Walk.length_map] at heq
      have hp0 : p.length = 0 := by omega
      exact hne (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hp0))

lemma branch_adj_mem (T : BipTree) {u w x y : T.V} (huw : T.graph.Adj u w)
    (hx : x ∈ T.branch u w) (hxu : x ≠ u) (hxy : T.graph.Adj x y) : y ∈ T.branch u w := by
  by_cases hyu : y = u
  · exact hyu ▸ T.mem_branch_self u w
  · rcases T.mem_branch.1 hx with rfl | ⟨_, _, hr⟩
    · exact (hxu rfl).elim
    · refine T.mem_branch.2 (Or.inr ⟨hyu, huw.ne.symm, ?_⟩)
      have he : (T.graph.induce ({u}ᶜ : Set T.V)).Adj ⟨y, hyu⟩ ⟨x, hxu⟩ := hxy.symm
      exact he.reachable.trans hr

lemma branchSub_degree_self (T : BipTree) {u w : T.V} (huw : T.graph.Adj u w) :
    (T.branchSub u w huw).graph.degree ⟨u, T.mem_branch_self u w⟩ = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨w, T.adj_mem_branch huw⟩, huw, fun x hx => Subtype.ext ?_⟩
  have hx' : T.graph.Adj u x.1 := hx
  by_contra hxw
  exact hx'.ne (T.branch_disjoint hx' huw hxw (T.adj_mem_branch hx') x.2).symm

lemma branchSub_degree_of_ne (T : BipTree) {u w : T.V} (huw : T.graph.Adj u w)
    (x : T.branch u w) (hxu : x.1 ≠ u) :
    (T.branchSub u w huw).graph.degree x = T.graph.degree x.1 := by
  rw [degree_sub_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
  exact T.branch_adj_mem huw x.2 hxu

lemma branchSub_isLeaf_iff (T : BipTree) {u w : T.V} (huw : T.graph.Adj u w)
    (x : T.branch u w) : (T.branchSub u w huw).IsLeaf x ↔ x.1 = u ∨ T.IsLeaf x.1 := by
  by_cases hxu : x.1 = u
  · have hxe : x = ⟨u, T.mem_branch_self u w⟩ := Subtype.ext hxu
    rw [hxe]
    exact ⟨fun _ => Or.inl rfl, fun _ => T.branchSub_degree_self huw⟩
  · simp only [hxu, false_or]
    exact Iff.of_eq (congrArg (· = 1) (T.branchSub_degree_of_ne huw x hxu))

lemma branchSub_edges_pos (T : BipTree) {u w : T.V} (huw : T.graph.Adj u w) :
    1 ≤ (T.branchSub u w huw).edges := by
  have : ({u, w} : Finset T.V) ⊆ T.branch u w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with hzu | hz
    · exact hzu ▸ T.mem_branch_self u w
    · rw [Finset.mem_singleton.1 hz]; exact T.adj_mem_branch huw
  have hc : 2 ≤ (T.branch u w).card :=
    (Finset.card_pair huw.ne) ▸ Finset.card_le_card this
  change 1 ≤ Fintype.card (T.branch u w) - 1
  rw [Fintype.card_coe]
  omega

lemma branch_erase_biUnion (T : BipTree) (u : T.V) :
    (T.graph.neighborFinset u).biUnion (fun w => (T.branch u w).erase u) =
      Finset.univ.erase u := by
  ext v
  simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact ⟨fun ⟨_, _, hvu, _⟩ => hvu, fun hvu =>
    let ⟨w, huw, hv⟩ := T.exists_branch_of_ne hvu; ⟨w, huw, hvu, hv⟩⟩

lemma branch_erase_disjoint (T : BipTree) (u : T.V) :
    ((T.graph.neighborFinset u : Set T.V)).PairwiseDisjoint fun w => (T.branch u w).erase u := by
  intro w₁ hw₁ w₂ hw₂ hne
  refine Finset.disjoint_left.2 fun v hv₁ hv₂ => ?_
  exact (Finset.mem_erase.1 hv₁).1 (T.branch_disjoint
    ((SimpleGraph.mem_neighborFinset _ _ _).1 hw₁)
    ((SimpleGraph.mem_neighborFinset _ _ _).1 hw₂) hne
    (Finset.mem_erase.1 hv₁).2 (Finset.mem_erase.1 hv₂).2)

lemma sum_branch_edges (T : BipTree) (u : T.V) :
    ∑ w ∈ T.graph.neighborFinset u, ((T.branch u w).card - 1) = T.edges := by
  have h1 : ∑ w ∈ T.graph.neighborFinset u, ((T.branch u w).erase u).card =
      (Finset.univ.erase u).card := by
    rw [← Finset.card_biUnion (T.branch_erase_disjoint u), T.branch_erase_biUnion u]
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
  change _ = Fintype.card T.V - 1
  rw [← h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.card_erase_of_mem (T.mem_branch_self u w)]

end BipTree

/-! ## Section 4: Branching random walk weights and projections -/

instance instDecidableIsSideHom (H : Host) (T : BipTree) (φ : T.V → H.V) :
    Decidable (IsSideHom H T φ) :=
  inferInstanceAs (Decidable ((∀ u, H.side (φ u) = T.side u) ∧
    ∀ u v, T.graph.Adj u v → H.graph.Adj (φ u) (φ v)))

instance instDecidableIsCopy (H : Host) (T : BipTree) (φ : T.V → H.V) :
    Decidable (IsCopy H T φ) :=
  inferInstanceAs (Decidable (IsSideHom H T φ ∧ ∀ u v, φ u = φ v → u = v))

/-- The finite set of all side-preserving homomorphisms `T → H`. -/
def sideHomFinset (H : Host) (T : BipTree) : Finset (T.V → H.V) :=
  Finset.univ.filter fun φ => IsSideHom H T φ

@[simp] lemma mem_sideHomFinset {H : Host} {T : BipTree} {φ : T.V → H.V} :
    φ ∈ sideHomFinset H T ↔ IsSideHom H T φ := by
  simp [sideHomFinset]

lemma IsSideHom.restrict {H : Host} {T : BipTree} {S : Finset T.V} (hS : T.IsSubtree S)
    {φ : T.V → H.V} (hφ : IsSideHom H T φ) : IsSideHom H (T.sub S hS) (restrictMap S φ) :=
  ⟨fun x => hφ.1 x.1, fun x y h => hφ.2 x.1 y.1 h⟩

lemma IsCopy.restrict {H : Host} {T : BipTree} {S : Finset T.V} (hS : T.IsSubtree S)
    {φ : T.V → H.V} (hφ : IsCopy H T φ) : IsCopy H (T.sub S hS) (restrictMap S φ) :=
  ⟨hφ.1.restrict hS, fun _ _ h => Subtype.ext (hφ.2 h)⟩

lemma treeWeight_pos (H : Host) (T : BipTree) (φ : T.V → H.V) : 0 < treeWeight H T φ :=
  Finset.prod_pos fun u _ => zpow_pos (H.rho_pos (φ u)) _

lemma treeWeight_nonneg (H : Host) (T : BipTree) (φ : T.V → H.V) : 0 ≤ treeWeight H T φ :=
  (treeWeight_pos H T φ).le

lemma famWeight_nonneg (H : Host) (T : BipTree) (F : Finset (T.V → H.V)) :
    0 ≤ famWeight H T F :=
  Finset.sum_nonneg fun φ _ => treeWeight_nonneg H T φ

lemma famWeight_mono {H : Host} {T : BipTree} {F₁ F₂ : Finset (T.V → H.V)} (h : F₁ ⊆ F₂) :
    famWeight H T F₁ ≤ famWeight H T F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun φ _ _ => treeWeight_nonneg H T φ

lemma famWeight_sdiff {H : Host} {T : BipTree} {F₁ F₂ : Finset (T.V → H.V)} (h : F₂ ⊆ F₁) :
    famWeight H T (F₁ \ F₂) = famWeight H T F₁ - famWeight H T F₂ :=
  Finset.sum_sdiff_eq_sub h

lemma treeNorm_pos (H : Host) (T : BipTree) : 0 < treeNorm H T := by
  dsimp [treeNorm]
  exact mul_pos (mul_pos H.edgeCount_pos (zpow_pos H.ha _)) (zpow_pos H.hb _)

lemma treeNorm_ne_zero (H : Host) (T : BipTree) : treeNorm H T ≠ 0 :=
  (treeNorm_pos H T).ne'

/-- Exact ratio `w_T(φ) / Z_T = (1 / E) ∏_u D(φ u)^{1 - deg_T u}`. -/
theorem treeWeight_div_norm (H : Host) (T : BipTree) {φ : T.V → H.V} (hφ : IsSideHom H T φ) :
    treeWeight H T φ / treeNorm H T =
      (1 / H.edgeCount) * ∏ u : T.V, H.degR (φ u) ^ (1 - (T.graph.degree u : ℤ)) := by
  have hsum_exp : ∀ s : Bool,
      ∑ u ∈ Finset.univ.filter fun u : T.V => T.side u = s, ((T.graph.degree u : ℤ) - 1) =
        (T.countSide (!s) : ℤ) - 1 := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
      T.sum_degree_side s]
    have hc := T.countSide_add
    have he := T.edges_add_one
    cases s <;> simp only [Bool.not_false, Bool.not_true, BipTree.countSide] at hc ⊢ <;> omega
  have hnum : ∏ u : T.V, H.sideMin (H.side (φ u)) ^ ((T.graph.degree u : ℤ) - 1) =
      H.a ^ ((T.countSide true : ℤ) - 1) * H.b ^ ((T.countSide false : ℤ) - 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : T.V => T.side u = false)]
    have hL : ∏ u ∈ Finset.univ.filter (fun u : T.V => T.side u = false),
        H.sideMin (H.side (φ u)) ^ ((T.graph.degree u : ℤ) - 1) =
        H.a ^ ((T.countSide true : ℤ) - 1) := by
      have hse := hsum_exp false
      simp only [Bool.not_false] at hse
      rw [← hse, ← BipTree.prod_zpow_eq _ H.ha.ne']
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [hφ.1 u, (Finset.mem_filter.1 hu).2]; rfl
    have hR : ∏ u ∈ Finset.univ.filter (fun u : T.V => ¬ T.side u = false),
        H.sideMin (H.side (φ u)) ^ ((T.graph.degree u : ℤ) - 1) =
        H.b ^ ((T.countSide false : ℤ) - 1) := by
      have hse := hsum_exp true
      simp only [Bool.not_true] at hse
      have hfeq : Finset.univ.filter (fun u : T.V => ¬ T.side u = false) =
          Finset.univ.filter (fun u : T.V => T.side u = true) := by
        ext u; simp [Bool.not_eq_false]
      rw [hfeq, ← hse, ← BipTree.prod_zpow_eq _ H.hb.ne']
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [hφ.1 u, (Finset.mem_filter.1 hu).2]; rfl
    rw [hL, hR]
  have hsplit : treeWeight H T φ =
      (∏ u : T.V, H.sideMin (H.side (φ u)) ^ ((T.graph.degree u : ℤ) - 1)) *
      (∏ u : T.V, H.degR (φ u) ^ (1 - (T.graph.degree u : ℤ))) := by
    rw [treeWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Host.rho, div_zpow, div_eq_mul_inv, ← zpow_neg]
    congr 2; ring
  rw [hsplit, hnum, treeNorm]
  have hE := H.edgeCount_ne_zero
  have ha : H.a ^ ((T.countSide true : ℤ) - 1) ≠ 0 := zpow_ne_zero _ H.ha.ne'
  have hb : H.b ^ ((T.countSide false : ℤ) - 1) ≠ 0 := zpow_ne_zero _ H.hb.ne'
  field_simp

lemma treeWeight_sub_eq_prod (H : Host) (T : BipTree) (S : Finset T.V) (hS : T.IsSubtree S)
    (ψ : S → H.V) :
    treeWeight H (T.sub S hS) ψ =
      ∏ x : S, H.rho (ψ x) ^ (((S.filter fun y => T.graph.Adj x.1 y).card : ℤ) - 1) := by
  rw [treeWeight]
  exact Finset.prod_congr rfl fun x _ => by
    congr 2; exact_mod_cast T.degree_sub_eq_card_filter S hS x

/-- Pointwise weight factor when adding a leaf `w` attached to `p ∈ S`. -/
lemma treeWeight_sub_insert (H : Host) {T : BipTree} {S : Finset T.V} {w p : T.V}
    (hw : w ∉ S) (hS : T.IsSubtree S) (hSw : T.IsSubtree (insert w S))
    (hp : p ∈ S) (hwp : T.graph.Adj w p) (huniq : ∀ q, q ∈ S ∧ T.graph.Adj w q → q = p)
    (ψ : ↥(insert w S) → H.V) :
    treeWeight H (T.sub (insert w S) hSw) ψ =
      H.rho (ψ ⟨p, Finset.mem_insert_of_mem hp⟩) *
        treeWeight H (T.sub S hS) (fun x => ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) := by
  classical
  let F : T.V → ℝ := fun u =>
    if hu : u ∈ insert w S then H.rho (ψ ⟨u, hu⟩) ^
      (((T.sub (insert w S) hSw).graph.degree ⟨u, hu⟩ : ℤ) - 1) else 1
  have hlhs : treeWeight H (T.sub (insert w S) hSw) ψ = ∏ u ∈ insert w S, F u := by
    rw [treeWeight_sub_eq_prod, ← Finset.prod_coe_sort (insert w S) F]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [F, x.2, ↓reduceDIte, T.degree_sub_eq_card_filter]
  rw [hlhs, Finset.prod_insert hw]
  have hw0 : F w = 1 := by
    simp only [F, Finset.mem_insert_self, ↓reduceDIte]
    rw [T.degree_sub_insert_self hSw hp hwp huniq]
    simp
  rw [hw0, one_mul, ← Finset.prod_coe_sort S F]
  have hS_eq : ∏ x : S, F x.1 = ∏ x : S,
      (if x.1 = p then H.rho (ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) else 1) *
        H.rho (ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ^
          (((S.filter fun y => T.graph.Adj x.1 y).card : ℤ) - 1) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [F, Finset.mem_insert_of_mem x.2, ↓reduceDIte]
    rw [T.degree_sub_insert_of_mem hw hS hSw hwp huniq x, T.degree_sub_eq_card_filter]
    split_ifs
    · push_cast
      rw [show (((S.filter fun y => T.graph.Adj x.1 y).card : ℤ) + 1 - 1) =
        1 + (((S.filter fun y => T.graph.Adj x.1 y).card : ℤ) - 1) by ring,
        zpow_add₀ (H.rho_ne_zero _), zpow_one]
    · simp
  rw [hS_eq, Finset.prod_mul_distrib]
  have hite : ∏ x : S, (if x.1 = p then H.rho (ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) else 1) =
      H.rho (ψ ⟨p, Finset.mem_insert_of_mem hp⟩) := by
    have : ∏ x : S, (if x.1 = p then H.rho (ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) else 1) =
        ∏ x : S, if x = ⟨p, hp⟩ then H.rho (ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) else 1 :=
      Finset.prod_congr rfl fun x _ => by simp [Subtype.ext_iff]
    rw [this, Finset.prod_ite_eq' (Finset.univ : Finset S) ⟨p, hp⟩
      (fun x : S => H.rho (ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩))]
    simp
  rw [hite, treeWeight_sub_eq_prod]

/-- Normalization factor when adding a leaf `w` attached to `p ∈ S`. -/
lemma treeNorm_sub_insert (H : Host) {T : BipTree} {S : Finset T.V} {w p : T.V}
    (hw : w ∉ S) (hS : T.IsSubtree S) (hSw : T.IsSubtree (insert w S))
    (hwp : T.graph.Adj w p) :
    treeNorm H (T.sub (insert w S) hSw) =
      H.sideMin (T.side p) * treeNorm H (T.sub S hS) := by
  have hcs : ∀ (A : Finset T.V) (hA : T.IsSubtree A) (s : Bool),
      (T.sub A hA).countSide s = (A.filter fun x => T.side x = s).card := by
    intro A hA s
    dsimp [BipTree.countSide, BipTree.sub]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_filter.2 ⟨x.2, (Finset.mem_filter.1 hx).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => let ⟨hyA, hys⟩ := Finset.mem_filter.1 hy
        ⟨⟨y, hyA⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hys⟩, rfl⟩)
  have hne := T.bip w p hwp
  dsimp only [treeNorm]
  rw [hcs, hcs, hcs, hcs, Finset.filter_insert, Finset.filter_insert]
  cases hsp : T.side p <;> cases hsw : T.side w <;> simp_all only [ne_eq, not_true_eq_false,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, Host.sideMin]
  · rw [Finset.card_insert_of_notMem (by simp [hw])]
    push_cast
    rw [show (((S.filter fun x => T.side x = true).card : ℤ) + 1 - 1) =
      1 + (((S.filter fun x => T.side x = true).card : ℤ) - 1) by ring,
      zpow_add₀ H.ha.ne', zpow_one]
    ring
  · rw [Finset.card_insert_of_notMem (by simp [hw])]
    push_cast
    rw [show (((S.filter fun x => T.side x = false).card : ℤ) + 1 - 1) =
      1 + (((S.filter fun x => T.side x = false).card : ℤ) - 1) by ring,
      zpow_add₀ H.hb.ne', zpow_one]
    ring

/-- One-step conditional leaf-extension identity: extending a fixed homomorphism `f` on `S`
to `insert w S` by placing `w` in `A` scales normalized weight by `|A ∩ N(f p)| / D(f p)`. -/
lemma sum_treeWeight_sub_insert_mem (H : Host) {T : BipTree} {S : Finset T.V} {w p : T.V}
    (hw : w ∉ S) (hS : T.IsSubtree S) (hSw : T.IsSubtree (insert w S))
    (hp : p ∈ S) (hwp : T.graph.Adj w p) (huniq : ∀ q, q ∈ S ∧ T.graph.Adj w q → q = p)
    {f : S → H.V} (hf : IsSideHom H (T.sub S hS) f) (A : Finset H.V) :
    (∑ g ∈ (sideHomFinset H (T.sub (insert w S) hSw)).filter
      (fun g => (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) = f ∧
        g ⟨w, Finset.mem_insert_self w S⟩ ∈ A),
      treeWeight H (T.sub (insert w S) hSw) g) / treeNorm H (T.sub (insert w S) hSw) =
      ((A ∩ H.graph.neighborFinset (f ⟨p, hp⟩)).card : ℝ) / H.degR (f ⟨p, hp⟩) *
        (treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS)) := by
  classical
  let ext : H.V → (↥(insert w S) → H.V) := fun y x =>
    if hx : x.1 ∈ S then f ⟨x.1, hx⟩ else y
  let tgt := (sideHomFinset H (T.sub (insert w S) hSw)).filter
    (fun g => (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) = f ∧
      g ⟨w, Finset.mem_insert_self w S⟩ ∈ A)
  have hsum : ∑ g ∈ tgt, treeWeight H (T.sub (insert w S) hSw) g =
      ∑ y ∈ A ∩ H.graph.neighborFinset (f ⟨p, hp⟩),
        treeWeight H (T.sub (insert w S) hSw) (ext y) := by
    refine (Finset.sum_bij (fun y _ => ext y) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro y hy
      obtain ⟨hyA, hyN⟩ := Finset.mem_inter.1 hy
      have hyadj : H.graph.Adj (f ⟨p, hp⟩) y := (SimpleGraph.mem_neighborFinset _ _ _).1 hyN
      refine Finset.mem_filter.2 ⟨mem_sideHomFinset.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x
        dsimp only [ext]
        split_ifs with hx
        · exact hf.1 ⟨x.1, hx⟩
        · have hxw : x.1 = w := (Finset.mem_insert.1 x.2).resolve_right hx
          have h1 := H.bip _ _ hyadj
          have h2 := T.bip _ _ hwp
          have h3 : H.side (f ⟨p, hp⟩) = T.side p := hf.1 ⟨p, hp⟩
          rw [hxw]
          revert h1 h2; rw [h3]
          cases H.side y <;> cases T.side w <;> cases T.side p <;> decide
      · intro a b hab
        have hab' : T.graph.Adj a.1 b.1 := hab
        dsimp only [ext]
        split_ifs with ha hb hb
        · exact hf.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab'
        · have hbw : b.1 = w := (Finset.mem_insert.1 b.2).resolve_right hb
          have hwa : T.graph.Adj w a.1 := Eq.mp (congrArg (fun v => T.graph.Adj v a.1) hbw) hab'.symm
          have hap : a.1 = p := huniq a.1 ⟨ha, hwa⟩
          have : (⟨a.1, ha⟩ : S) = ⟨p, hp⟩ := Subtype.ext hap
          simpa [this] using hyadj
        · have haw : a.1 = w := (Finset.mem_insert.1 a.2).resolve_right ha
          have hwb : T.graph.Adj w b.1 := Eq.mp (congrArg (fun v => T.graph.Adj v b.1) haw) hab'
          have hbp : b.1 = p := huniq b.1 ⟨hb, hwb⟩
          have : (⟨b.1, hb⟩ : S) = ⟨p, hp⟩ := Subtype.ext hbp
          simpa [this] using hyadj.symm
        · have haw : a.1 = w := (Finset.mem_insert.1 a.2).resolve_right ha
          have hbw : b.1 = w := (Finset.mem_insert.1 b.2).resolve_right hb
          exact (hab'.ne (haw.trans hbw.symm)).elim
      · funext x; simp [ext, x.2]
      · simp [ext, hw, hyA]
    · intro y₁ _ y₂ _ heq
      have := congrFun heq ⟨w, Finset.mem_insert_self w S⟩
      simpa [ext, hw] using this
    · intro g hg
      obtain ⟨hgm, hgf, hgw⟩ := Finset.mem_filter.1 hg
      have hgh := mem_sideHomFinset.1 hgm
      refine ⟨g ⟨w, Finset.mem_insert_self w S⟩, Finset.mem_inter.2 ⟨hgw, ?_⟩, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        have := hgh.2 ⟨p, Finset.mem_insert_of_mem hp⟩ ⟨w, Finset.mem_insert_self w S⟩ hwp.symm
        rwa [← congrFun hgf ⟨p, hp⟩]
      · funext x
        dsimp only [ext]
        split_ifs with hx
        · exact (congrFun hgf ⟨x.1, hx⟩).symm
        · have hxw : x.1 = w := (Finset.mem_insert.1 x.2).resolve_right hx
          congr 1; exact Subtype.ext hxw.symm
  rw [show ∑ g ∈ tgt, _ = _ from hsum]
  have hconst : ∀ y, treeWeight H (T.sub (insert w S) hSw) (ext y) =
      H.rho (f ⟨p, hp⟩) * treeWeight H (T.sub S hS) f := by
    intro y
    rw [treeWeight_sub_insert H hw hS hSw hp hwp huniq (ext y)]
    congr 1
    · simp [ext, hp]
    · congr 1; funext x; simp [ext, x.2]
  simp_rw [hconst, Finset.sum_const, nsmul_eq_mul,
    treeNorm_sub_insert H hw hS hSw hwp, Host.rho]
  have hsp : H.side (f ⟨p, hp⟩) = T.side p := hf.1 ⟨p, hp⟩
  rw [hsp]
  have hsm := (H.sideMin_pos (T.side p)).ne'
  have hd := H.degR_ne_zero (f ⟨p, hp⟩)
  have hZ := treeNorm_ne_zero H (T.sub S hS)
  field_simp

/-- Subtree-to-subtree restriction identity: summing normalized weights over all extensions of
`f` on `S` to a larger subtree `S'` equals `w_S(f) / Z_S`. -/
lemma sum_treeWeight_sub_restrict (H : Host) {T : BipTree} {S S' : Finset T.V}
    (hS : T.IsSubtree S) (hS' : T.IsSubtree S') (hsub : S ⊆ S')
    {f : S → H.V} (hf : IsSideHom H (T.sub S hS) f) :
    (∑ g ∈ (sideHomFinset H (T.sub S' hS')).filter
      (fun g => (fun x : S => g ⟨x.1, hsub x.2⟩) = f),
      treeWeight H (T.sub S' hS') g) / treeNorm H (T.sub S' hS') =
      treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS) := by
  suffices ∀ d (S' : Finset T.V) (hS' : T.IsSubtree S') (hsub : S ⊆ S'),
      S'.card - S.card = d →
      (∑ g ∈ (sideHomFinset H (T.sub S' hS')).filter
        (fun g => (fun x : S => g ⟨x.1, hsub x.2⟩) = f),
        treeWeight H (T.sub S' hS') g) / treeNorm H (T.sub S' hS') =
        treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS) from
    this _ S' hS' hsub rfl
  intro d
  induction d with
  | zero =>
    intro S' hS' hsub hd
    have heq : S = S' := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst heq
    have hflt : (sideHomFinset H (T.sub S hS')).filter (fun g => g = f) = {f} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨mem_sideHomFinset.2 (h ▸ hf), h⟩⟩
    rw [hflt, Finset.sum_singleton]
  | succ d ih =>
    intro S' hS' hsub hd
    have hne : S ≠ S' := fun h => by subst h; omega
    obtain ⟨w, hw_sd, hleaf⟩ := T.exists_leaf_mem_sdiff hS hS' hsub hne
    obtain ⟨hwS', hwS⟩ := Finset.mem_sdiff.1 hw_sd
    let S₁ := S'.erase w
    have hS₁ : T.IsSubtree S₁ := T.isSubtree_erase_leaf hS' hwS' hleaf
    have hsub₁ : S ⊆ S₁ := fun x hx => Finset.mem_erase.2 ⟨fun h => hwS (h ▸ hx), hsub hx⟩
    have hw₁ : w ∉ S₁ := Finset.notMem_erase w S'
    have hins : insert w S₁ = S' := Finset.insert_erase hwS'
    have hcard₁ : S₁.card - S.card = d := by
      rw [Finset.card_erase_of_mem hwS']; have := Finset.card_le_card hsub; omega
    have hSw : T.IsSubtree (insert w S₁) := hins ▸ hS'
    obtain ⟨p, ⟨hp₁, hwp⟩, huniq⟩ := T.existsUnique_adj_of_isSubtree_insert hw₁ hS₁ hSw
    have hstep : (∑ g ∈ (sideHomFinset H (T.sub (insert w S₁) hSw)).filter
        (fun g => (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem (hsub₁ x.2)⟩) = f),
        treeWeight H (T.sub (insert w S₁) hSw) g) / treeNorm H (T.sub (insert w S₁) hSw) =
        (∑ h ∈ (sideHomFinset H (T.sub S₁ hS₁)).filter
          (fun h => (fun x : S => h ⟨x.1, hsub₁ x.2⟩) = f),
          treeWeight H (T.sub S₁ hS₁) h) / treeNorm H (T.sub S₁ hS₁) := by
      let res : (↥(insert w S₁) → H.V) → (S₁ → H.V) := fun g x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      let big := (sideHomFinset H (T.sub (insert w S₁) hSw)).filter
        (fun g => (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem (hsub₁ x.2)⟩) = f)
      let small := (sideHomFinset H (T.sub S₁ hS₁)).filter
        (fun h => (fun x : S => h ⟨x.1, hsub₁ x.2⟩) = f)
      rw [Finset.sum_div, Finset.sum_div]
      rw [← Finset.sum_fiberwise_of_maps_to (t := small) (g := res) (by
        intro g hg
        obtain ⟨hgm, hgf⟩ := Finset.mem_filter.1 hg
        exact Finset.mem_filter.2 ⟨mem_sideHomFinset.2 ⟨fun x => (mem_sideHomFinset.1 hgm).1 _,
          fun x y hxy => (mem_sideHomFinset.1 hgm).2 _ _ hxy⟩, hgf⟩)]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhh : IsSideHom H (T.sub S₁ hS₁) h := mem_sideHomFinset.1 (Finset.mem_filter.1 hh).1
      have hhf := (Finset.mem_filter.1 hh).2
      rw [← Finset.sum_div]
      have hfib : big.filter (fun g => res g = h) =
          (sideHomFinset H (T.sub (insert w S₁) hSw)).filter
            (fun g => res g = h ∧ g ⟨w, Finset.mem_insert_self w S₁⟩ ∈ Finset.univ) := by
        ext g; simp only [big, Finset.mem_filter, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨⟨hm, _⟩, hr⟩; exact ⟨hm, hr⟩
        · rintro ⟨hm, hr⟩; refine ⟨⟨hm, ?_⟩, hr⟩; funext x; exact congrFun (hr ▸ hhf) x
      rw [hfib]
      have hone := sum_treeWeight_sub_insert_mem H hw₁ hS₁ hSw hp₁ hwp huniq hhh Finset.univ
      rw [Finset.univ_inter, SimpleGraph.card_neighborFinset_eq_degree] at hone
      have h1 : ((H.graph.degree (h ⟨p, hp₁⟩) : ℕ) : ℝ) / H.degR (h ⟨p, hp₁⟩) = 1 :=
        div_self (H.degR_ne_zero _)
      rw [h1, one_mul] at hone
      exact hone
    have hEq : (∑ g ∈ (sideHomFinset H (T.sub S' hS')).filter
        (fun g => (fun x : S => g ⟨x.1, hsub x.2⟩) = f),
        treeWeight H (T.sub S' hS') g) / treeNorm H (T.sub S' hS') =
        (∑ g ∈ (sideHomFinset H (T.sub (insert w S₁) hSw)).filter
          (fun g => (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem (hsub₁ x.2)⟩) = f),
          treeWeight H (T.sub (insert w S₁) hSw) g) / treeNorm H (T.sub (insert w S₁) hSw) := by
      have aux : ∀ (A B : Finset T.V) (h : A = B) (hA : T.IsSubtree A) (hB : T.IsSubtree B)
          (hsA : S ⊆ A) (hsB : S ⊆ B),
          (∑ g ∈ (sideHomFinset H (T.sub B hB)).filter
            (fun g => (fun x : S => g ⟨x.1, hsB x.2⟩) = f),
            treeWeight H (T.sub B hB) g) / treeNorm H (T.sub B hB) =
          (∑ g ∈ (sideHomFinset H (T.sub A hA)).filter
            (fun g => (fun x : S => g ⟨x.1, hsA x.2⟩) = f),
            treeWeight H (T.sub A hA) g) / treeNorm H (T.sub A hA) := by
        rintro A _ rfl _ _ _ _; rfl
      exact aux (insert w S₁) S' hins hSw hS' (fun _ hx => Finset.mem_insert_of_mem (hsub₁ hx)) hsub
    rw [hEq, hstep]
    exact ih S₁ hS₁ hsub₁ hcard₁

/-- Restriction identity from the whole tree `T` to any nonempty connected subtree `S`. -/
theorem sum_treeWeight_restrict (H : Host) (T : BipTree) {S : Finset T.V} (hS : T.IsSubtree S)
    {f : S → H.V} (hf : IsSideHom H (T.sub S hS) f) :
    (∑ φ ∈ (sideHomFinset H T).filter (fun φ => restrictMap S φ = f),
      treeWeight H T φ) / treeNorm H T =
      treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS) := by
  have hu := sum_treeWeight_sub_restrict H hS T.isSubtree_univ (Finset.subset_univ S) hf
  let Tu := T.sub Finset.univ T.isSubtree_univ
  have hdeg : ∀ u : T.V, Tu.graph.degree ⟨u, Finset.mem_univ u⟩ = T.graph.degree u := by
    intro u
    rw [BipTree.degree_sub_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  have hw_eq : ∀ φ : T.V → H.V, treeWeight H T φ = treeWeight H Tu (fun x => φ x.1) := by
    intro φ
    rw [treeWeight, treeWeight_sub_eq_prod]
    refine Finset.prod_bij (fun u _ => (⟨u, Finset.mem_univ u⟩ : ↥(Finset.univ : Finset T.V)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun u _ => by rw [← hdeg u, T.degree_sub_eq_card_filter])
  have hcs : ∀ s, Tu.countSide s = T.countSide s := by
    intro s; dsimp [BipTree.countSide]
    exact Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, Finset.mem_univ y⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩, rfl⟩)
  have hZ : treeNorm H T = treeNorm H Tu := by simp [treeNorm, hcs]
  rw [hZ, ← hu]
  congr 1
  refine Finset.sum_bij (fun φ _ x => φ x.1) ?_ ?_ ?_ (fun φ _ => hw_eq φ)
  · intro φ hφ
    obtain ⟨hm, hr⟩ := Finset.mem_filter.1 hφ
    exact Finset.mem_filter.2 ⟨mem_sideHomFinset.2 ((mem_sideHomFinset.1 hm).restrict _), hr⟩
  · intro φ₁ _ φ₂ _ h; funext u; exact congrFun h ⟨u, Finset.mem_univ u⟩
  · intro g hg
    obtain ⟨hm, hr⟩ := Finset.mem_filter.1 hg
    have hgh := mem_sideHomFinset.1 hm
    exact ⟨fun u => g ⟨u, Finset.mem_univ u⟩,
      Finset.mem_filter.2 ⟨mem_sideHomFinset.2 ⟨fun u => hgh.1 ⟨u, Finset.mem_univ u⟩,
        fun u v huv => hgh.2 ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv⟩, hr⟩, rfl⟩

/-- Equation `(eq:proj)`: normalized weight of maps whose restriction to `S` falls in `B`. -/
theorem famWeight_restrict_eq (H : Host) (T : BipTree) {S : Finset T.V} (hS : T.IsSubtree S)
    (B : Finset (S → H.V)) (hB : ∀ f ∈ B, IsSideHom H (T.sub S hS) f) :
    famWeight H T ((sideHomFinset H T).filter fun φ => restrictMap S φ ∈ B) / treeNorm H T =
      famWeight H (T.sub S hS) B / treeNorm H (T.sub S hS) := by
  dsimp only [famWeight]
  rw [Finset.sum_div, Finset.sum_div,
    ← Finset.sum_fiberwise_of_maps_to (t := B) (g := restrictMap S)
      (fun φ hφ => (Finset.mem_filter.1 hφ).2)]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← Finset.sum_div, ← sum_treeWeight_restrict H T hS (hB f hf)]
  congr 2; ext φ; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hf⟩, h2⟩⟩

/-- Inequality form of `(eq:proj)` for any subfamily `F` of side-homomorphisms. -/
theorem famWeight_restrict_le (H : Host) (T : BipTree) {S : Finset T.V} (hS : T.IsSubtree S)
    {F : Finset (T.V → H.V)} (hF : ∀ φ ∈ F, IsSideHom H T φ)
    (B : Finset (S → H.V)) :
    famWeight H T (F.filter fun φ => restrictMap S φ ∈ B) / treeNorm H T ≤
      famWeight H (T.sub S hS) B / treeNorm H (T.sub S hS) := by
  let B' := B.filter fun f => IsSideHom H (T.sub S hS) f
  have hsub : F.filter (fun φ => restrictMap S φ ∈ B) ⊆
      (sideHomFinset H T).filter (fun φ => restrictMap S φ ∈ B') := by
    intro φ hφ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hφ
    exact Finset.mem_filter.2 ⟨mem_sideHomFinset.2 (hF φ h1),
      Finset.mem_filter.2 ⟨h2, (hF φ h1).restrict hS⟩⟩
  calc _ ≤ famWeight H T ((sideHomFinset H T).filter fun φ => restrictMap S φ ∈ B') /
            treeNorm H T :=
          div_le_div_of_nonneg_right (famWeight_mono hsub) (treeNorm_pos H T).le
    _ = famWeight H (T.sub S hS) B' / treeNorm H (T.sub S hS) :=
          famWeight_restrict_eq H T hS B' fun _ hf => (Finset.mem_filter.1 hf).2
    _ ≤ _ := div_le_div_of_nonneg_right (famWeight_mono (Finset.filter_subset _ _))
          (treeNorm_pos H _).le

/-- Single-vertex rooted weight: fixing `φ r = v` sums `w_T(φ)` to `(D(v) / E) Z_T`. -/
theorem sum_treeWeight_root (H : Host) (T : BipTree) (r : T.V) {v : H.V}
    (hv : H.side v = T.side r) :
    ∑ φ ∈ (sideHomFinset H T).filter (fun φ => φ r = v), treeWeight H T φ =
      (H.degR v / H.edgeCount) * treeNorm H T := by
  let S : Finset T.V := {r}
  have hS : T.IsSubtree S := T.isSubtree_singleton r
  let f : S → H.V := fun _ => v
  have hf : IsSideHom H (T.sub S hS) f := by
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · have hx : x.1 = r := Finset.mem_singleton.1 x.2
      simpa [f, BipTree.sub, hx] using hv
    · exact ((show T.graph.Adj x.1 y.1 from hxy).ne
        ((Finset.mem_singleton.1 x.2).trans (Finset.mem_singleton.1 y.2).symm)).elim
  have hres := sum_treeWeight_restrict H T hS hf
  have hflt : (sideHomFinset H T).filter (fun φ => restrictMap S φ = f) =
      (sideHomFinset H T).filter (fun φ => φ r = v) := by
    ext φ; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun h => congrFun h ⟨r, Finset.mem_singleton_self r⟩,
      fun h => funext fun x => by
        change φ x.1 = v
        rw [Finset.mem_singleton.1 x.2, h]⟩
  rw [hflt] at hres
  have hdeg0 : (T.sub S hS).graph.degree ⟨r, Finset.mem_singleton_self r⟩ = 0 := by
    rw [BipTree.degree_sub_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hadj
    exact hadj.ne (Finset.mem_singleton.1 hy).symm
  have huniv_S : (Finset.univ : Finset S) = {⟨r, Finset.mem_singleton_self r⟩} := by
    ext x; simp [Subtype.ext_iff, S]
  have hw1 : treeWeight H (T.sub S hS) f = (H.rho v)⁻¹ := by
    rw [treeWeight_sub_eq_prod, show (Finset.univ : Finset S) = {⟨r, Finset.mem_singleton_self r⟩}
      from huniv_S, Finset.prod_singleton]
    have hd0 : (S.filter fun y => T.graph.Adj r y).card = 0 := by
      rw [← T.degree_sub_eq_card_filter S hS ⟨r, Finset.mem_singleton_self r⟩]; exact hdeg0
    rw [hd0]; simp [f]
  have hZ1 : treeNorm H (T.sub S hS) = H.edgeCount * (H.sideMin (T.side r))⁻¹ := by
    have hcs : ∀ s, (T.sub S hS).countSide s = if T.side r = s then 1 else 0 := by
      intro s
      rw [BipTree.countSide,
        show (Finset.univ : Finset (T.sub S hS).V) = {⟨r, Finset.mem_singleton_self r⟩} from huniv_S,
        Finset.filter_singleton]
      change (if T.side r = s then ({⟨r, _⟩} : Finset S) else ∅).card = _
      split_ifs <;> simp
    dsimp [treeNorm]
    rw [hcs true, hcs false]
    cases T.side r <;> simp [Host.sideMin]
  rw [hw1, hZ1, Host.rho, hv] at hres
  have hsm := (H.sideMin_pos (T.side r)).ne'
  have hE := H.edgeCount_ne_zero
  have hZ := treeNorm_ne_zero H T
  rw [div_eq_iff hZ] at hres
  rw [hres]
  field_simp

/-- Total weight identity: `∑_{IsSideHom H T φ} w_T(φ) = Z_T`. -/
theorem sum_treeWeight_eq_treeNorm (H : Host) (T : BipTree) :
    famWeight H T (sideHomFinset H T) = treeNorm H T := by
  obtain ⟨r⟩ := T.nonempty
  dsimp only [famWeight]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.filter fun v : H.V => H.side v = T.side r)
    (g := fun φ : T.V → H.V => φ r)
    (fun φ hφ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_sideHomFinset.1 hφ).1 r⟩)]
  have hterm : ∀ v ∈ Finset.univ.filter (fun v : H.V => H.side v = T.side r),
      ∑ φ ∈ (sideHomFinset H T).filter (fun φ => φ r = v), treeWeight H T φ =
        (H.degR v / H.edgeCount) * treeNorm H T :=
    fun v hv => sum_treeWeight_root H T r (Finset.mem_filter.1 hv).2
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div, H.sum_degR_side,
    div_self H.edgeCount_ne_zero, one_mul]

/-- One-step extension-set bound: any set `B` of valid extensions of `f` across an extension pair
`(S, S')` carries weight at most `(|B| / b) · Z_T · (w_S(f) / Z_S)`. -/
theorem famWeight_ext_set_le (H : Host) (T : BipTree) {S S' : Finset T.V}
    (hp : T.IsExtPair (S, S')) {f : S → H.V} (hf : IsSideHom H (T.sub S hp.1) f)
    {B : Finset (S' → H.V)}
    (hB : ∀ g ∈ B, IsSideHom H (T.sub S' hp.2.1) g ∧ (fun x : S => g ⟨x.1, hp.2.2.1 x.2⟩) = f) :
    famWeight H (T.sub S' hp.2.1) B / treeNorm H (T.sub S' hp.2.1) ≤
      (B.card : ℝ) / H.b * (treeWeight H (T.sub S hp.1) f / treeNorm H (T.sub S hp.1)) := by
  have aux : ∀ (w : T.V) (hw : w ∉ S) (S' : Finset T.V) (hins : S' = insert w S)
      (hS : T.IsSubtree S) (hS' : T.IsSubtree S') (hsub : S ⊆ S')
      (hf : IsSideHom H (T.sub S hS) f) (B : Finset (S' → H.V))
      (hB : ∀ g ∈ B, IsSideHom H (T.sub S' hS') g ∧ (fun x : S => g ⟨x.1, hsub x.2⟩) = f),
      famWeight H (T.sub S' hS') B / treeNorm H (T.sub S' hS') ≤
        (B.card : ℝ) / H.b * (treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS)) := by
    rintro w hw _ rfl hS hS' _ hf B hB
    obtain ⟨p, ⟨hpS, hwp⟩, huniq⟩ := T.existsUnique_adj_of_isSubtree_insert hw hS hS'
    let A : Finset H.V := B.image fun g => g ⟨w, Finset.mem_insert_self w S⟩
    have hsubB : B ⊆ (sideHomFinset H (T.sub (insert w S) hS')).filter
        (fun g => (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) = f ∧
          g ⟨w, Finset.mem_insert_self w S⟩ ∈ A) := by
      intro g hg
      exact Finset.mem_filter.2 ⟨mem_sideHomFinset.2 (hB g hg).1, (hB g hg).2,
        Finset.mem_image_of_mem _ hg⟩
    calc famWeight H (T.sub (insert w S) hS') B / treeNorm H (T.sub (insert w S) hS')
        ≤ _ := div_le_div_of_nonneg_right (famWeight_mono hsubB) (treeNorm_pos H _).le
      _ = ((A ∩ H.graph.neighborFinset (f ⟨p, hpS⟩)).card : ℝ) / H.degR (f ⟨p, hpS⟩) *
            (treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS)) :=
          sum_treeWeight_sub_insert_mem H hw hS hS' hpS hwp huniq hf A
      _ ≤ (B.card : ℝ) / H.b * (treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (div_nonneg (treeWeight_nonneg H _ _) (treeNorm_pos H _).le)
          have hA : (A ∩ H.graph.neighborFinset (f ⟨p, hpS⟩)).card ≤ B.card :=
            (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
          calc ((A ∩ H.graph.neighborFinset (f ⟨p, hpS⟩)).card : ℝ) / H.degR (f ⟨p, hpS⟩)
              ≤ (B.card : ℝ) / H.degR (f ⟨p, hpS⟩) :=
                div_le_div_of_nonneg_right (Nat.cast_le.2 hA) (H.degR_pos _).le
            _ ≤ (B.card : ℝ) / H.b :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) H.hb (H.b_le_degR _)
  obtain ⟨w, hw, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hp.2.2.1, hp.2.2.2.symm⟩
  exact aux w hw S' hins.symm hp.1 hp.2.1 hp.2.2.1 hf B hB

/-- Conditional endpoint atom bound: for distinct `u ≠ v` and fixed `φ u = x`, `φ v = y`
has probability at most `1 / b` (normalized over all maps: `(D(x) / E) / b`). -/
theorem famWeight_fix_two_le (H : Host) (T : BipTree) {u v : T.V} (huv : u ≠ v)
    (x y : H.V) :
    famWeight H T ((sideHomFinset H T).filter fun φ => φ u = x ∧ φ v = y) / treeNorm H T ≤
      (H.degR x / H.edgeCount) / H.b := by
  classical
  by_cases hxs : H.side x = T.side u
  · obtain ⟨p, hp⟩ := T.isTree.connected.exists_isPath u v
    let S' : Finset T.V := p.support.toFinset
    have huS' : u ∈ S' := List.mem_toFinset.2 p.start_mem_support
    have hvS' : v ∈ S' := List.mem_toFinset.2 p.end_mem_support
    have hS' : T.IsSubtree S' := by
      have : Nonempty S' := ⟨⟨u, huS'⟩⟩
      let q : (T.graph.induce (S' : Set T.V)).Walk ⟨u, huS'⟩ ⟨v, hvS'⟩ :=
        p.induce (S' : Set T.V) fun z hz => List.mem_toFinset.2 hz
      have hreach : ∀ z : S', (T.graph.induce (S' : Set T.V)).Reachable ⟨u, huS'⟩ z := by
        intro z
        have hz_p : z.1 ∈ p.support := List.mem_toFinset.1 z.2
        have hz_q : z ∈ q.support := by
          dsimp [q]
          rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
          exact hz_p
        exact ⟨q.takeUntil z hz_q⟩
      exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
    have hS : T.IsSubtree (S'.erase v) := by
      refine T.isSubtree_erase_leaf hS' hvS' ?_
      rw [BipTree.IsLeaf, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      have hpr := hp.reverse
      have hpr_ne : ∀ (a b : T.V) (pr : T.graph.Walk a b), a = v → b = u →
          pr.IsPath → pr.support = p.reverse.support →
          ∃! z : S', (T.sub S' hS').graph.Adj ⟨v, hvS'⟩ z := by
        rintro a b pr ha hb hpr hsup
        cases pr with
        | nil => exact (huv (hb.symm.trans ha)).elim
        | @cons _ w _ hvw q =>
          have hvw' : T.graph.Adj v w := ha ▸ hvw
          have hwS' : w ∈ S' := List.mem_toFinset.2 (by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, ← hsup]; simp)
          refine ⟨⟨w, hwS'⟩, hvw', fun z hvz => Subtype.ext ?_⟩
          have hvz' : T.graph.Adj a z.1 := ha.symm ▸ hvz
          by_contra hzw
          have hzp : z.1 ∈ (SimpleGraph.Walk.cons hvw q).support := by
            rw [hsup, SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact List.mem_toFinset.1 z.2
          have hz_q : z.1 ∈ q.support := by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hzp
            exact hzp.resolve_left hvz'.ne.symm
          let tk := (SimpleGraph.Walk.cons hvw q).takeUntil z.1 hzp
          have htk : tk.IsPath := hpr.takeUntil hzp
          have h1 : (SimpleGraph.Walk.cons hvz' .nil).IsPath := BipTree.isPath_single hvz'
          have heq := congrArg (fun r : T.graph.Path a z.1 => r.val)
            (BipTree.path_eq_of_acyclic T.isTree.isAcyclic ⟨tk, htk⟩ ⟨_, h1⟩)
          dsimp [tk] at heq
          rw [SimpleGraph.Walk.takeUntil_cons hz_q hvz'.ne] at heq
          injection heq with _ ht
          cases q.takeUntil z.1 hz_q <;> simp_all
      exact hpr_ne v u p.reverse rfl rfl hpr rfl
    let S := S'.erase v
    have hvS : v ∉ S := Finset.notMem_erase v S'
    have huS : u ∈ S := Finset.mem_erase.2 ⟨huv, huS'⟩
    have hins : insert v S = S' := Finset.insert_erase hvS'
    have hSw : T.IsSubtree (insert v S) := hins ▸ hS'
    obtain ⟨p₀, ⟨hp₀S, hvp₀⟩, huniq⟩ := T.existsUnique_adj_of_isSubtree_insert hvS hS hSw
    let T_Sw := T.sub (insert v S) hSw
    let B : Finset (↥(insert v S) → H.V) :=
      (sideHomFinset H T_Sw).filter fun g =>
        g ⟨u, Finset.mem_insert_of_mem huS⟩ = x ∧ g ⟨v, Finset.mem_insert_self v S⟩ = y
    have hproj := famWeight_restrict_le H T hSw
      (F := (sideHomFinset H T).filter fun φ => φ u = x ∧ φ v = y)
      (fun φ hφ => mem_sideHomFinset.1 (Finset.mem_filter.1 hφ).1) B
    have heq_f : ((sideHomFinset H T).filter fun φ => φ u = x ∧ φ v = y).filter
        (fun φ => restrictMap (insert v S) φ ∈ B) =
        (sideHomFinset H T).filter fun φ => φ u = x ∧ φ v = y := by
      ext φ; simp only [Finset.mem_filter, mem_sideHomFinset,
        and_iff_left_iff_imp, and_imp]
      intro h1 h2 h3
      exact Finset.mem_filter.2 ⟨mem_sideHomFinset.2 (h1.restrict hSw), h2, h3⟩
    rw [heq_f] at hproj
    refine hproj.trans ?_
    let res : (↥(insert v S) → H.V) → (S → H.V) := fun g z => g ⟨z.1, Finset.mem_insert_of_mem z.2⟩
    let small := (sideHomFinset H (T.sub S hS)).filter fun f => f ⟨u, huS⟩ = x
    dsimp only [famWeight]
    rw [Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to (t := small) (g := res) (by
      intro g hg
      obtain ⟨hm, hgu, _⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨mem_sideHomFinset.2
        ⟨fun z => (mem_sideHomFinset.1 hm).1 _, fun a b h => (mem_sideHomFinset.1 hm).2 _ _ h⟩,
        hgu⟩)]
    calc ∑ f ∈ small, ∑ g ∈ B.filter (fun g => res g = f),
          treeWeight H T_Sw g / treeNorm H T_Sw
        ≤ ∑ f ∈ small, (1 / H.b) * (treeWeight H (T.sub S hS) f / treeNorm H (T.sub S hS)) := by
          refine Finset.sum_le_sum fun f hf => ?_
          rw [← Finset.sum_div]
          have hfh := mem_sideHomFinset.1 (Finset.mem_filter.1 hf).1
          have hsubB : B.filter (fun g => res g = f) ⊆
              (sideHomFinset H T_Sw).filter
                (fun g => res g = f ∧ g ⟨v, Finset.mem_insert_self v S⟩ ∈ ({y} : Finset H.V)) := by
            intro g hg
            obtain ⟨hgB, hgf⟩ := Finset.mem_filter.1 hg
            exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hgB).1, hgf,
              Finset.mem_singleton.2 (Finset.mem_filter.1 hgB).2.2⟩
          have hmono : ∑ g ∈ B.filter (fun g => res g = f), treeWeight H T_Sw g ≤
              ∑ g ∈ (sideHomFinset H T_Sw).filter
                (fun g => res g = f ∧ g ⟨v, Finset.mem_insert_self v S⟩ ∈ ({y} : Finset H.V)),
                treeWeight H T_Sw g :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubB fun _ _ _ => treeWeight_nonneg H T_Sw _
          refine (div_le_div_of_nonneg_right hmono (treeNorm_pos H T_Sw).le).trans ?_
          rw [sum_treeWeight_sub_insert_mem H hvS hS hSw hp₀S hvp₀ huniq hfh {y}]
          refine mul_le_mul_of_nonneg_right ?_
            (div_nonneg (treeWeight_nonneg H _ _) (treeNorm_pos H _).le)
          have hc : (({y} : Finset H.V) ∩ H.graph.neighborFinset (f ⟨p₀, hp₀S⟩)).card ≤ 1 :=
            Finset.card_le_card Finset.inter_subset_left
          calc _ ≤ (1 : ℝ) / H.degR (f ⟨p₀, hp₀S⟩) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hc) (H.degR_pos _).le
            _ ≤ 1 / H.b := div_le_div_of_nonneg_left zero_le_one H.hb (H.b_le_degR _)
      _ = (1 / H.b) * ((∑ f ∈ small, treeWeight H (T.sub S hS) f) / treeNorm H (T.sub S hS)) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ = (H.degR x / H.edgeCount) / H.b := by
          rw [sum_treeWeight_root H (T.sub S hS) ⟨u, huS⟩ hxs,
            mul_div_cancel_right₀ _ (treeNorm_ne_zero H _)]
          ring
  · have hem : (sideHomFinset H T).filter (fun φ => φ u = x ∧ φ v = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro φ hφ ⟨rfl, _⟩
      exact hxs ((mem_sideHomFinset.1 hφ).1 u)
    rw [hem]
    simp only [famWeight, Finset.sum_empty, zero_div]
    exact div_nonneg (div_nonneg (H.degR_pos x).le H.edgeCount_pos.le) H.hb.le

/-- Injectivity bound: non-injective side-homomorphisms carry weight at most
`((|V(T)| choose 2) / b) · Z_T`. -/
theorem famWeight_not_inj_le (H : Host) (T : BipTree) :
    famWeight H T ((sideHomFinset H T).filter fun φ => ¬ Function.Injective φ) ≤
      ((Fintype.card T.V).choose 2 : ℝ) / H.b * treeNorm H T := by
  classical
  let pairs := (Finset.univ : Finset (T.V × T.V)).filter fun p => p.1 ≠ p.2
  have hcov : ∀ φ ∈ (sideHomFinset H T).filter (fun φ => ¬ Function.Injective φ),
      2 * treeWeight H T φ ≤ ∑ p ∈ pairs,
        if φ p.1 = φ p.2 then treeWeight H T φ else 0 := by
    intro φ hφ
    have hni := (Finset.mem_filter.1 hφ).2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨u, v, heq, huv⟩ := hni
    have hsub : ({(u, v), (v, u)} : Finset (T.V × T.V)) ⊆ pairs := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩
      · rw [Finset.mem_singleton.1 hp]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm huv⟩
    calc 2 * treeWeight H T φ
        = ∑ p ∈ ({(u, v), (v, u)} : Finset (T.V × T.V)),
            if φ p.1 = φ p.2 then treeWeight H T φ else 0 := by
          rw [Finset.sum_pair (by simp [huv])]
          simp [heq, two_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
          split_ifs
          · exact treeWeight_nonneg H T φ
          · exact le_rfl
  have h2 : 2 * (famWeight H T ((sideHomFinset H T).filter fun φ => ¬ Function.Injective φ) /
      treeNorm H T) ≤ (pairs.card : ℝ) / H.b := by
    rw [← mul_div_assoc, famWeight, Finset.mul_sum]
    calc (∑ φ ∈ (sideHomFinset H T).filter (fun φ => ¬ Function.Injective φ),
            2 * treeWeight H T φ) / treeNorm H T
        ≤ (∑ φ ∈ sideHomFinset H T, ∑ p ∈ pairs,
            if φ p.1 = φ p.2 then treeWeight H T φ else 0) / treeNorm H T := by
          refine div_le_div_of_nonneg_right ((Finset.sum_le_sum hcov).trans ?_)
            (treeNorm_pos H T).le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact treeWeight_nonneg H T _; exact le_rfl]
      _ = ∑ p ∈ pairs, (∑ φ ∈ (sideHomFinset H T).filter (fun φ => φ p.1 = φ p.2),
            treeWeight H T φ) / treeNorm H T := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ _p ∈ pairs, (1 / H.b) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
          rw [← Finset.sum_fiberwise_of_maps_to
            (t := Finset.univ.filter fun x : H.V => H.side x = T.side p.1)
            (g := fun φ : T.V → H.V => φ p.1)
            (fun φ hφ => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (mem_sideHomFinset.1 (Finset.mem_filter.1 hφ).1).1 p.1⟩), Finset.sum_div]
          calc ∑ x ∈ Finset.univ.filter (fun x : H.V => H.side x = T.side p.1),
                famWeight H T (((sideHomFinset H T).filter fun φ => φ p.1 = φ p.2).filter
                  fun φ => φ p.1 = x) / treeNorm H T
              ≤ ∑ x ∈ Finset.univ.filter (fun x : H.V => H.side x = T.side p.1),
                  (H.degR x / H.edgeCount) / H.b := by
                refine Finset.sum_le_sum fun x _ => ?_
                have : ((sideHomFinset H T).filter fun φ => φ p.1 = φ p.2).filter
                    (fun φ => φ p.1 = x) =
                    (sideHomFinset H T).filter fun φ => φ p.1 = x ∧ φ p.2 = x := by
                  ext φ; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2.symm.trans h3⟩,
                    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2.trans h3.symm⟩, h2⟩⟩
                rw [this]
                exact famWeight_fix_two_le H T hne x x
            _ = 1 / H.b := by
                rw [← Finset.sum_div, ← Finset.sum_div, H.sum_degR_side,
                  div_self H.edgeCount_ne_zero]
      _ = (pairs.card : ℝ) / H.b := by simp [div_eq_mul_inv]
  have hpairs : pairs.card = 2 * (Fintype.card T.V).choose 2 := by
    have hdiag : pairs.card + (Finset.univ.filter fun p : T.V × T.V => p.1 = p.2).card =
        Fintype.card T.V * Fintype.card T.V := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun p : T.V × T.V => p.1 ≠ p.2)
      simpa [pairs, Fintype.card_prod] using this
    have hd : (Finset.univ.filter fun p : T.V × T.V => p.1 = p.2).card = Fintype.card T.V :=
      Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.1 ha).2.symm.trans
          (h.trans (Finset.mem_filter.1 hb).2)))
        (fun u _ => ⟨(u, u), by simp, rfl⟩)
    rw [Nat.choose_two_right]
    have hev : Fintype.card T.V * (Fintype.card T.V - 1) =
        2 * (Fintype.card T.V * (Fintype.card T.V - 1) / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd).symm
    have hpos := T.card_pos
    cases h : Fintype.card T.V with
    | zero => omega
    | succ k => simp only [h, Nat.add_sub_cancel] at hdiag hd hev ⊢; nlinarith
  rw [hpairs] at h2
  push_cast at h2
  rw [mul_div_assoc] at h2
  exact (div_le_iff₀ (treeNorm_pos H T)).1 (by linarith)

/-- Equation `(eq:split)`: splitting `T` at `u` factors `w_T(φ)` across the incident branches
with an extra factor `ρ(φ u)^{deg_T(u) - 1}`. -/
theorem treeWeight_split (H : Host) (T : BipTree) (u : T.V) (φ : T.V → H.V) :
    treeWeight H T φ =
      H.rho (φ u) ^ ((T.graph.degree u : ℤ) - 1) *
        ∏ w ∈ (T.graph.neighborFinset u).attach,
          treeWeight H (T.branchSub u w.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 w.2))
            (restrictMap (T.branch u w.1) φ) := by
  rw [treeWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  congr 1
  have hterm : ∀ w ∈ (T.graph.neighborFinset u).attach,
      treeWeight H (T.branchSub u w.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 w.2))
        (restrictMap (T.branch u w.1) φ) =
      ∏ v ∈ (T.branch u w.1).erase u, H.rho (φ v) ^ ((T.graph.degree v : ℤ) - 1) := by
    intro w _
    have huw : T.graph.Adj u w.1 := (SimpleGraph.mem_neighborFinset _ _ _).1 w.2
    rw [treeWeight_sub_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨u, T.mem_branch_self u w.1⟩)]
    have hdu : ((T.branch u w.1).filter fun y => T.graph.Adj u y).card = 1 := by
      have h1 := T.degree_sub_eq_card_filter (T.branch u w.1) (T.isSubtree_branch huw)
        ⟨u, T.mem_branch_self u w.1⟩
      exact h1.symm.trans (T.branchSub_degree_self huw)
    rw [hdu]
    simp only [restrictMap, Nat.cast_one, sub_self, zpow_zero, one_mul]
    refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hx).1 (Subtype.ext h), x.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro v hv
      obtain ⟨hvu, hvb⟩ := Finset.mem_erase.1 hv
      exact ⟨⟨v, hvb⟩, Finset.mem_erase.2 ⟨fun h => hvu (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro x hx
      have hxu : x.1 ≠ u := fun h => (Finset.mem_erase.1 hx).1 (Subtype.ext h)
      rw [← T.degree_sub_eq_card_filter (T.branch u w.1) (T.isSubtree_branch huw),
        T.branchSub_degree_of_ne huw x hxu]
  rw [Finset.prod_congr rfl hterm]
  rw [show (∏ w ∈ (T.graph.neighborFinset u).attach,
        ∏ v ∈ (T.branch u w.1).erase u, H.rho (φ v) ^ ((T.graph.degree v : ℤ) - 1)) =
      ∏ w ∈ T.graph.neighborFinset u,
        ∏ v ∈ (T.branch u w).erase u, H.rho (φ v) ^ ((T.graph.degree v : ℤ) - 1) from
    Finset.prod_attach (T.graph.neighborFinset u)
      (fun w => ∏ v ∈ (T.branch u w).erase u, H.rho (φ v) ^ ((T.graph.degree v : ℤ) - 1))]
  rw [← Finset.prod_biUnion (T.branch_erase_disjoint u), T.branch_erase_biUnion u]

lemma treeWeight_split_le (H : Host) (T : BipTree) {u : T.V} (hu : T.IsNonleaf u)
    (φ : T.V → H.V) :
    treeWeight H T φ ≤
      ∏ w ∈ (T.graph.neighborFinset u).attach,
        treeWeight H (T.branchSub u w.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 w.2))
          (restrictMap (T.branch u w.1) φ) := by
  rw [treeWeight_split H T u φ]
  have hexp : 0 ≤ (T.graph.degree u : ℤ) - 1 := by dsimp [BipTree.IsNonleaf] at hu; omega
  have hρ : H.rho (φ u) ^ ((T.graph.degree u : ℤ) - 1) ≤ 1 := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hexp
    rw [hk, zpow_natCast]
    exact pow_le_one₀ (H.rho_nonneg _) (H.rho_le_one _)
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => treeWeight_nonneg H _ _) hρ

/-- Gluing two subtrees sharing a single vertex `u` multiplies their weights by `ρ(φ u)`. -/
theorem treeWeight_glue (H : Host) {T : BipTree} {S₁ S₂ : Finset T.V} {u : T.V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) (h₁₂ : T.IsSubtree (S₁ ∪ S₂))
    (hint : S₁ ∩ S₂ = {u}) (φ : T.V → H.V) :
    treeWeight H (T.sub (S₁ ∪ S₂) h₁₂) (restrictMap (S₁ ∪ S₂) φ) =
      H.rho (φ u) *
        treeWeight H (T.sub S₁ h₁) (restrictMap S₁ φ) *
        treeWeight H (T.sub S₂ h₂) (restrictMap S₂ φ) := by
  have hu₁ : u ∈ S₁ := (Finset.mem_inter.1 (hint ▸ Finset.mem_singleton_self u)).1
  have hu₂ : u ∈ S₂ := (Finset.mem_inter.1 (hint ▸ Finset.mem_singleton_self u)).2
  have hu₁₂ : u ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ hu₁
  have hdu : (T.sub (S₁ ∪ S₂) h₁₂).graph.degree ⟨u, hu₁₂⟩ =
      (T.sub S₁ h₁).graph.degree ⟨u, hu₁⟩ + (T.sub S₂ h₂).graph.degree ⟨u, hu₂⟩ := by
    rw [T.degree_sub_eq_card_filter, T.degree_sub_eq_card_filter, T.degree_sub_eq_card_filter,
      Finset.filter_union, Finset.card_union_of_disjoint]
    refine Finset.disjoint_left.2 fun v hv₁ hv₂ => ?_
    have hvu : v = u := Finset.mem_singleton.1 (hint ▸ Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hv₁).1, (Finset.mem_filter.1 hv₂).1⟩)
    exact (Finset.mem_filter.1 hv₁).2.ne hvu.symm
  have hd₁ : ∀ v (hv : v ∈ S₁), v ≠ u →
      (T.sub (S₁ ∪ S₂) h₁₂).graph.degree ⟨v, Finset.mem_union_left S₂ hv⟩ =
        (T.sub S₁ h₁).graph.degree ⟨v, hv⟩ := by
    intro v hv hvu
    rw [T.degree_sub_eq_card_filter, T.degree_sub_eq_card_filter]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩⟩
    rintro ⟨hz₁ | hz₂, hvz⟩
    · exact ⟨hz₁, hvz⟩
    · by_cases hzu : z = u
      · exact ⟨hzu ▸ hu₁, hvz⟩
      · exact (T.not_adj_of_inter_singleton h₁ h₂ hint hv hvu hz₂ hzu hvz).elim
  have hd₂ : ∀ v (hv : v ∈ S₂), v ≠ u →
      (T.sub (S₁ ∪ S₂) h₁₂).graph.degree ⟨v, Finset.mem_union_right S₁ hv⟩ =
        (T.sub S₂ h₂).graph.degree ⟨v, hv⟩ := by
    intro v hv hvu
    rw [T.degree_sub_eq_card_filter, T.degree_sub_eq_card_filter]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    rintro ⟨hz₁ | hz₂, hvz⟩
    · by_cases hzu : z = u
      · exact ⟨hzu ▸ hu₂, hvz⟩
      · exact (T.not_adj_of_inter_singleton h₁ h₂ hint hz₁ hzu hv hvu hvz.symm).elim
    · exact ⟨hz₂, hvz⟩
  have split_sub : ∀ (A : Finset T.V) (hA : T.IsSubtree A), u ∈ A →
      treeWeight H (T.sub A hA) (restrictMap A φ) =
        H.rho (φ u) ^ (((A.filter fun y => T.graph.Adj u y).card : ℤ) - 1) *
          ∏ v ∈ A.erase u, H.rho (φ v) ^ (((A.filter fun y => T.graph.Adj v y).card : ℤ) - 1) := by
    intro A hA huA
    let F : T.V → ℝ := fun v =>
      H.rho (φ v) ^ (((A.filter fun y => T.graph.Adj v y).card : ℤ) - 1)
    have htw : treeWeight H (T.sub A hA) (restrictMap A φ) = ∏ v ∈ A, F v := by
      rw [treeWeight_sub_eq_prod, ← Finset.prod_coe_sort A F]; rfl
    rw [htw, ← Finset.mul_prod_erase A F huA]
  rw [split_sub (S₁ ∪ S₂) h₁₂ hu₁₂, split_sub S₁ h₁ hu₁, split_sub S₂ h₂ hu₂]
  have hdu' : ((S₁ ∪ S₂).filter fun y => T.graph.Adj u y).card =
      (S₁.filter fun y => T.graph.Adj u y).card + (S₂.filter fun y => T.graph.Adj u y).card := by
    simpa only [T.degree_sub_eq_card_filter] using hdu
  have hρu : H.rho (φ u) ^ ((((S₁ ∪ S₂).filter fun y => T.graph.Adj u y).card : ℤ) - 1) =
      H.rho (φ u) *
        H.rho (φ u) ^ (((S₁.filter fun y => T.graph.Adj u y).card : ℤ) - 1) *
        H.rho (φ u) ^ (((S₂.filter fun y => T.graph.Adj u y).card : ℤ) - 1) := by
    have hduZ : ((((S₁ ∪ S₂).filter fun y => T.graph.Adj u y).card : ℤ) - 1) =
        1 + (((S₁.filter fun y => T.graph.Adj u y).card : ℤ) - 1) +
          (((S₂.filter fun y => T.graph.Adj u y).card : ℤ) - 1) := by
      rw [hdu', Nat.cast_add]; ring
    rw [hduZ, zpow_add₀ (H.rho_ne_zero _), zpow_add₀ (H.rho_ne_zero _), zpow_one]
  have hdisj : Disjoint (S₁.erase u) (S₂.erase u) :=
    Finset.disjoint_left.2 fun v h1 h2 => (Finset.mem_erase.1 h1).1
      (Finset.mem_singleton.1 (hint ▸ Finset.mem_inter.2
        ⟨(Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩))
  have hp1 : ∏ v ∈ S₁.erase u,
      H.rho (φ v) ^ (((S₁.filter fun y => T.graph.Adj v y).card : ℤ) - 1) =
      ∏ v ∈ S₁.erase u,
        H.rho (φ v) ^ ((((S₁ ∪ S₂).filter fun y => T.graph.Adj v y).card : ℤ) - 1) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨hvu, hv₁⟩ := Finset.mem_erase.1 hv
    have := hd₁ v hv₁ hvu
    rw [T.degree_sub_eq_card_filter, T.degree_sub_eq_card_filter] at this
    rw [this]
  have hp2 : ∏ v ∈ S₂.erase u,
      H.rho (φ v) ^ (((S₂.filter fun y => T.graph.Adj v y).card : ℤ) - 1) =
      ∏ v ∈ S₂.erase u,
        H.rho (φ v) ^ ((((S₁ ∪ S₂).filter fun y => T.graph.Adj v y).card : ℤ) - 1) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨hvu, hv₂⟩ := Finset.mem_erase.1 hv
    have := hd₂ v hv₂ hvu
    rw [T.degree_sub_eq_card_filter, T.degree_sub_eq_card_filter] at this
    rw [this]
  rw [Finset.erase_union_distrib, Finset.prod_union hdisj, ← hp1, ← hp2, hρu]
  ring

/-! ## Section 5: Tree isomorphisms -/

/-- Side-preserving graph isomorphism between two labelled bipartite trees. -/
structure BipTree.Iso (T₁ T₂ : BipTree) where
  toIso : T₁.graph ≃g T₂.graph
  map_side : ∀ u, T₂.side (toIso u) = T₁.side u

namespace BipTree.Iso

def symm {T₁ T₂ : BipTree} (e : Iso T₁ T₂) : Iso T₂ T₁ where
  toIso := e.toIso.symm
  map_side u := by simpa using (e.map_side (e.toIso.symm u)).symm

lemma edges_eq {T₁ T₂ : BipTree} (e : Iso T₁ T₂) : T₁.edges = T₂.edges := by
  simp [BipTree.edges, Fintype.card_congr e.toIso.toEquiv]

lemma countSide_eq {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (s : Bool) :
    T₁.countSide s = T₂.countSide s :=
  Finset.card_bij (fun u _ => e.toIso u)
    (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [e.map_side, (Finset.mem_filter.1 hu).2]⟩)
    (fun _ _ _ _ h => e.toIso.injective h)
    (fun v hv => ⟨e.toIso.symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have := e.map_side (e.toIso.symm v)
      rw [e.toIso.apply_symm_apply] at this
      exact this.symm.trans (Finset.mem_filter.1 hv).2⟩, e.toIso.apply_symm_apply v⟩)

lemma treeNorm_eq {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (H : Host) :
    treeNorm H T₁ = treeNorm H T₂ := by
  simp [treeNorm, e.countSide_eq]

lemma isLeaf_iff {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (u : T₁.V) :
    T₂.IsLeaf (e.toIso u) ↔ T₁.IsLeaf u := by
  simp [BipTree.IsLeaf, e.toIso.degree_eq]

def leafEquiv {T₁ T₂ : BipTree} (e : Iso T₁ T₂) : T₁.Leaf ≃ T₂.Leaf where
  toFun u := ⟨e.toIso u.1, (e.isLeaf_iff u.1).2 u.2⟩
  invFun v := ⟨e.toIso.symm v.1, (e.symm.isLeaf_iff v.1).2 v.2⟩
  left_inv u := Subtype.ext (e.toIso.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.toIso.apply_symm_apply v.1)

lemma isSideHom_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) {H : Host} {φ : T₂.V → H.V} :
    IsSideHom H T₁ (φ ∘ e.toIso) ↔ IsSideHom H T₂ φ := by
  constructor
  · rintro ⟨hs, ha⟩
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · have h1 := hs (e.toIso.symm v)
      have h2 := e.map_side (e.toIso.symm v)
      rw [Function.comp_apply, e.toIso.apply_symm_apply] at h1
      rw [e.toIso.apply_symm_apply] at h2
      exact h1.trans h2.symm
    · have h1 := ha (e.toIso.symm u) (e.toIso.symm v) (e.toIso.symm.map_rel_iff.2 huv)
      rw [Function.comp_apply, Function.comp_apply,
        e.toIso.apply_symm_apply, e.toIso.apply_symm_apply] at h1
      exact h1
  · rintro ⟨hs, ha⟩
    exact ⟨fun u => by rw [Function.comp_apply, hs, e.map_side],
      fun u v huv => ha _ _ (e.toIso.map_rel_iff.2 huv)⟩

lemma isCopy_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) {H : Host} {φ : T₂.V → H.V} :
    IsCopy H T₁ (φ ∘ e.toIso) ↔ IsCopy H T₂ φ := by
  simp [IsCopy, e.isSideHom_comp]

lemma treeWeight_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (H : Host) (φ : T₂.V → H.V) :
    treeWeight H T₁ (φ ∘ e.toIso) = treeWeight H T₂ φ := by
  dsimp [treeWeight]
  exact Fintype.prod_equiv e.toIso.toEquiv _ _ fun u => by
    simp [e.toIso.degree_eq]

lemma famWeight_image_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (H : Host)
    (F : Finset (T₂.V → H.V)) :
    famWeight H T₁ (F.image fun φ => φ ∘ e.toIso) = famWeight H T₂ F := by
  dsimp [famWeight]
  rw [Finset.sum_image fun φ₁ _ φ₂ _ h => funext fun v => by
    simpa using congrFun h (e.toIso.symm v)]
  exact Finset.sum_congr rfl fun φ _ => e.treeWeight_comp H φ

lemma leafClass_image_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (H : Host)
    (F : Finset (T₂.V → H.V)) (y : T₂.Leaf → H.V) :
    T₁.leafClass (F.image fun φ => φ ∘ e.toIso) (y ∘ e.leafEquiv) =
      (T₂.leafClass F y).image fun φ => φ ∘ e.toIso := by
  ext ψ; simp only [BipTree.leafClass, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨φ, hφ, rfl⟩, hlv⟩
    refine ⟨φ, ⟨hφ, funext fun v => ?_⟩, rfl⟩
    have := congrFun hlv (e.leafEquiv.symm v)
    simpa [BipTree.leafVec, leafEquiv] using this
  · rintro ⟨φ, ⟨hφ, hlv⟩, rfl⟩
    refine ⟨⟨φ, hφ, rfl⟩, funext fun u => ?_⟩
    simpa [BipTree.leafVec, leafEquiv] using congrFun hlv (e.leafEquiv u)

lemma isLight_image_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (H : Host) (η : ℕ)
    (F : Finset (T₂.V → H.V)) (y : T₂.Leaf → H.V) :
    IsLight H T₁ η (F.image fun φ => φ ∘ e.toIso) (y ∘ e.leafEquiv) ↔ IsLight H T₂ η F y := by
  simp [IsLight, e.leafClass_image_comp, e.famWeight_image_comp, e.edges_eq]

lemma isHeavy_image_comp {T₁ T₂ : BipTree} (e : Iso T₁ T₂) (H : Host) (η : ℕ)
    (F : Finset (T₂.V → H.V)) (y : T₂.Leaf → H.V) :
    IsHeavy H T₁ η (F.image fun φ => φ ∘ e.toIso) (y ∘ e.leafEquiv) ↔ IsHeavy H T₂ η F y := by
  simp [IsHeavy, e.leafClass_image_comp, e.famWeight_image_comp, e.edges_eq]

end BipTree.Iso

/-! ## Section 6: Turan's theorem and deletion-order bound -/

/-- Edge form of Turan's theorem: a `K_{p+1}`-free graph on `q` vertices satisfies
`p · (2 |E(G)|) ≤ (p - 1) · q^2` for `p ≥ 1`. -/
theorem turan_edges_nat : ∀ (p : ℕ), 1 ≤ p →
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.CliqueFree (p + 1) → p * (2 * G.edgeFinset.card) ≤ (p - 1) * (Fintype.card α) ^ 2 := by
  intro p
  induction p with
  | zero => intro h; omega
  | succ p ih =>
    intro _ α _ _ G _ hfree
    by_cases hp : p = 0
    · subst hp
      have hem : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
          apply hfree {u, v}
          rw [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff]
          refine ⟨fun a ha b hb hab => ?_, Finset.card_pair huv.ne⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact huv
          · exact huv.symm
          · exact (hab rfl).elim
      simp [hem]
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 hp
      by_cases hne : (Finset.univ : Finset α).Nonempty
      · obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun x => G.degree x) hne
        let A := G.neighborFinset v
        let B := Finset.univ \ A
        let GA := G.induce (A : Set α)
        have hGAfree : GA.CliqueFree (p + 1) := by
          intro C hC
          let C' := insert v (C.image Subtype.val)
          have hvnot : v ∉ C.image Subtype.val := by
            intro hm
            obtain ⟨x, _, hxv⟩ := Finset.mem_image.1 hm
            exact G.loopless.irrefl v (hxv ▸ (SimpleGraph.mem_neighborFinset G v x.1).1 x.2)
          apply hfree C'
          rw [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff] at hC ⊢
          refine ⟨fun x hx y hy hxy => ?_, ?_⟩
          · simp only [C', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
              Set.mem_image, Finset.mem_coe] at hx hy
            rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
            · exact (hxy rfl).elim
            · exact (SimpleGraph.mem_neighborFinset G x b.1).1 b.2
            · exact ((SimpleGraph.mem_neighborFinset G y a.1).1 a.2).symm
            · exact hC.1 ha hb (fun h => hxy (congrArg Subtype.val h))
          · rw [Finset.card_insert_of_notMem hvnot, Finset.card_image_of_injective _ Subtype.val_injective,
              hC.2]
        have hih := ih hp1 GA hGAfree
        have hcardA : Fintype.card (A : Set α) = A.card := Fintype.card_coe A
        rw [hcardA] at hih
        have hedge : G.edgeFinset.card ≤ GA.edgeFinset.card + ∑ x ∈ B, G.degree x := by
          let f : A ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
          let eA := GA.edgeFinset.image (Sym2.map f)
          let eB := (B.sigma fun x => G.neighborFinset x).image fun q => s(q.1, q.2)
          have hsub : G.edgeFinset ⊆ eA ∪ eB := by
            intro e he
            induction e using Sym2.ind with
            | _ x y =>
              have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.1 he
              by_cases hx : x ∈ A
              · by_cases hy : y ∈ A
                · exact Finset.mem_union_left _ (Finset.mem_image.2
                    ⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.2 hxy, rfl⟩)
                · exact Finset.mem_union_right _ (Finset.mem_image.2
                    ⟨⟨y, x⟩, Finset.mem_sigma.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hy⟩,
                      (SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm⟩, Sym2.eq_swap⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.2
                  ⟨⟨x, y⟩, Finset.mem_sigma.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx⟩,
                    (SimpleGraph.mem_neighborFinset _ _ _).2 hxy⟩, rfl⟩)
          calc G.edgeFinset.card ≤ (eA ∪ eB).card := Finset.card_le_card hsub
            _ ≤ eA.card + eB.card := Finset.card_union_le _ _
            _ ≤ GA.edgeFinset.card + (B.sigma fun x => G.neighborFinset x).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = GA.edgeFinset.card + ∑ x ∈ B, G.degree x := by
                rw [Finset.card_sigma]; rfl
        have hsumB : ∑ x ∈ B, G.degree x ≤ B.card * A.card := by
          calc ∑ x ∈ B, G.degree x ≤ ∑ _x ∈ B, G.degree v :=
                Finset.sum_le_sum fun x _ => hvmax x (Finset.mem_univ x)
            _ = B.card * A.card := by simp [A, SimpleGraph.card_neighborFinset_eq_degree]
        have hq : A.card + B.card = Fintype.card α := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
            (Finset.subset_univ _), Finset.card_univ]
        rw [Nat.add_sub_cancel]
        zify [hp1] at hih hedge hsumB hq ⊢
        have hpZ : (1 : ℤ) ≤ p := by exact_mod_cast hp1
        have he1 : (p : ℤ) * (2 * G.edgeFinset.card) ≤
            (p - 1) * (A.card : ℤ) ^ 2 + 2 * p * B.card * A.card := by
          have : (p : ℤ) * (2 * G.edgeFinset.card) ≤
              (p : ℤ) * (2 * GA.edgeFinset.card + 2 * (B.card * A.card)) := by nlinarith
          nlinarith
        have hsq : 0 ≤ ((p : ℤ) * B.card - A.card) ^ 2 := sq_nonneg _
        have hbig : (p : ℤ) * (((p : ℤ) + 1) * (2 * G.edgeFinset.card)) ≤
            (p : ℤ) * ((p : ℤ) * (Fintype.card α : ℤ) ^ 2) := by
          have h1 : (p : ℤ) * (((p : ℤ) + 1) * (2 * G.edgeFinset.card)) ≤
              ((p : ℤ) + 1) * ((p - 1) * (A.card : ℤ) ^ 2 + 2 * p * B.card * A.card) := by
            have := mul_le_mul_of_nonneg_left he1 (show (0 : ℤ) ≤ p + 1 by linarith)
            linarith
          rw [← hq]; nlinarith
        exact le_of_mul_le_mul_left hbig (by linarith)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h0 : Fintype.card α = 0 := by rw [← Finset.card_univ, hne, Finset.card_empty]
        have hem : G.edgeFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e _
          induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x (hne ▸ Finset.mem_univ x)
        simp [h0, hem]

/-- Turan's theorem for ordered distinct non-adjacent pairs. -/
theorem turan_nonAdj_ordered {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {p : ℕ} (hp : 2 ≤ p)
    (hfree : G.CliqueFree p) :
    (Fintype.card α : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) - Fintype.card α ≤
      ((Finset.univ.filter fun x : α × α => x.1 ≠ x.2 ∧ ¬ G.Adj x.1 x.2).card : ℝ) := by
  have hp1 : 1 ≤ p - 1 := by omega
  have hfree' : G.CliqueFree (p - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
  have ht := turan_edges_nat (p - 1) hp1 G hfree'
  have hadj_card : (Finset.univ.filter fun x : α × α => G.Adj x.1 x.2).card =
      2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    rw [show (Finset.univ.filter fun x : α × α => G.Adj x.1 x.2).card =
        ((Finset.univ : Finset α).sigma fun x => G.neighborFinset x).card from
      Finset.card_bij (fun x _ => ⟨x.1, x.2⟩)
        (fun x hx => Finset.mem_sigma.2 ⟨Finset.mem_univ _,
          (SimpleGraph.mem_neighborFinset _ _ _).2 (Finset.mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
        (fun q hq => ⟨(q.1, q.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_sigma.1 hq).2⟩, rfl⟩)]
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun v _ => G.card_neighborFinset_eq_degree v
  have hdiag : (Finset.univ.filter fun x : α × α => x.1 = x.2).card = Fintype.card α :=
    Finset.card_bij (fun x _ => x.1) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.1 ha).2.symm.trans
        (h.trans (Finset.mem_filter.1 hb).2)))
      (fun v _ => ⟨(v, v), by simp, rfl⟩)
  have hpart : (Finset.univ.filter fun x : α × α => x.1 ≠ x.2 ∧ ¬ G.Adj x.1 x.2).card +
      (Finset.univ.filter fun x : α × α => G.Adj x.1 x.2).card +
      (Finset.univ.filter fun x : α × α => x.1 = x.2).card = Fintype.card α * Fintype.card α := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α × α)))
      (fun x => x.1 ≠ x.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x : α × α => x.1 ≠ x.2) (fun x => ¬ G.Adj x.1 x.2)
    have hf1 : (Finset.univ.filter fun x : α × α => x.1 ≠ x.2).filter (fun x => ¬ G.Adj x.1 x.2) =
        Finset.univ.filter fun x : α × α => x.1 ≠ x.2 ∧ ¬ G.Adj x.1 x.2 := by
      ext x; simp [Finset.mem_filter]
    have hf2 : (Finset.univ.filter fun x : α × α => x.1 ≠ x.2).filter (fun x => ¬ ¬ G.Adj x.1 x.2) =
        Finset.univ.filter fun x : α × α => G.Adj x.1 x.2 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, and_iff_right_iff_imp]
      exact SimpleGraph.Adj.ne
    have hf3 : Finset.univ.filter (fun x : α × α => ¬ x.1 ≠ x.2) =
        Finset.univ.filter fun x : α × α => x.1 = x.2 := by ext x; simp
    rw [hf1, hf2] at h2
    rw [hf3, Finset.card_univ, Fintype.card_prod] at h1
    omega
  rw [hadj_card, hdiag] at hpart
  have htR : ((p - 1 : ℕ) : ℝ) * (2 * G.edgeFinset.card : ℝ) ≤
      ((p - 1 : ℕ) - 1 : ℝ) * (Fintype.card α : ℝ) ^ 2 := by
    have hsub : ((p - 1 - 1 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [← hsub]; exact_mod_cast ht
  have hpR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.2 hp1
  have hpR' : (Fintype.card α : ℝ) ^ 2 - Fintype.card α -
      ((Finset.univ.filter fun x : α × α => x.1 ≠ x.2 ∧ ¬ G.Adj x.1 x.2).card : ℝ) =
      2 * G.edgeFinset.card := by
    have : ((Finset.univ.filter fun x : α × α => x.1 ≠ x.2 ∧ ¬ G.Adj x.1 x.2).card : ℝ) +
        2 * G.edgeFinset.card + Fintype.card α = (Fintype.card α : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hpart
    linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hpR]
  nlinarith

/-- Deletion-order bound (`even.tex` Section 4): if an injective list of `q` vertices in a
`K_p`-free graph (`p ≥ 2`) has at most `M` later non-neighbors after each vertex, then
`q ≤ 2 (p - 1) M + (p - 1)`. -/
theorem turan_deletion_bound {α : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    {p q : ℕ} (hp : 2 ≤ p) (hfree : G.CliqueFree p) {L : Fin q → α}
    (hinj : Function.Injective L) {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ i : Fin q,
      ((Finset.univ.filter fun j : Fin q => i < j ∧ ¬ G.Adj (L i) (L j)).card : ℝ) ≤ M) :
    (q : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) * M + ((p - 1 : ℕ) : ℝ) := by
  classical
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  by_cases hq : q = 0
  · subst hq; simp; nlinarith
  · have hqR : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
    let G' := G.comap L
    have hfree' : G'.CliqueFree p := by
      intro C hC
      apply hfree (C.image L)
      rw [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff] at hC ⊢
      refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_image_of_injective _ hinj, hC.2]⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact hC.1 ha hb fun h => hxy (congrArg L h)
    have ht := turan_nonAdj_ordered G' hp hfree'
    rw [Fintype.card_fin] at ht
    let ltSet := (Finset.univ : Finset (Fin q × Fin q)).filter fun x => x.1 < x.2 ∧ ¬ G.Adj (L x.1) (L x.2)
    let gtSet := (Finset.univ : Finset (Fin q × Fin q)).filter fun x => x.2 < x.1 ∧ ¬ G.Adj (L x.1) (L x.2)
    have hcard_eq : (Finset.univ.filter fun x : Fin q × Fin q => x.1 ≠ x.2 ∧ ¬ G'.Adj x.1 x.2).card =
        2 * ltSet.card := by
      have hun : (Finset.univ.filter fun x : Fin q × Fin q => x.1 ≠ x.2 ∧ ¬ G'.Adj x.1 x.2) =
          ltSet ∪ gtSet := by
        ext ⟨i, j⟩
        simp only [ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          G', SimpleGraph.comap_adj, ne_iff_lt_or_gt, or_and_right]
      have hdisj : Disjoint ltSet gtSet := Finset.disjoint_left.2 fun ⟨i, j⟩ h1 h2 =>
        lt_asymm (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.1
      have hswap : gtSet.card = ltSet.card :=
        Finset.card_bij (fun x _ => (x.2, x.1))
          (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1,
            fun h => (Finset.mem_filter.1 hx).2.2 h.symm⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun x hx => ⟨(x.2, x.1), Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 hx).2.1, fun h => (Finset.mem_filter.1 hx).2.2 h.symm⟩, rfl⟩)
      rw [hun, Finset.card_union_of_disjoint hdisj, hswap, two_mul]
    have hlt_le : (ltSet.card : ℝ) ≤ (q : ℝ) * M := by
      have hsig : ltSet.card =
          ∑ i : Fin q, (Finset.univ.filter fun j : Fin q => i < j ∧ ¬ G.Adj (L i) (L j)).card := by
        rw [← Finset.card_sigma]
        exact Finset.card_bij (fun x _ => ⟨x.1, x.2⟩)
          (fun x hx => Finset.mem_sigma.2 ⟨Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
          (fun p hp => ⟨(p.1, p.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2⟩, rfl⟩)
      rw [hsig, Nat.cast_sum]
      exact (Finset.sum_le_sum fun i _ => hstep i).trans (by simp)
    rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat] at ht
    have h1 : (q : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ≤ (q : ℝ) + 2 * ((q : ℝ) * M) := by linarith
    have h2 : (q : ℝ) ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * ((q : ℝ) * (1 + 2 * M)) := by
      have := (div_le_iff₀ hp1).1 h1; linarith
    nlinarith

/-! ## Section 7: Finite hypergraph Ramsey theorem -/

private lemma exists_subset_map_preimage {α β : Type*} [DecidableEq β]
    {g : α ↪ β} {S : Finset α} {e : Finset β} (he : e ⊆ S.map g) :
    ∃ e' ⊆ S, e'.card = e.card ∧ e'.map g = e := by
  classical
  have hmap : (S.filter fun x => g x ∈ e).map g = e := by
    ext y; simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.1 (he hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  exact ⟨S.filter fun x => g x ∈ e, Finset.filter_subset _ _,
    by rw [← Finset.card_map g, hmap], hmap⟩

/-- Two-color finite hypergraph Ramsey theorem (Erdos--Rado stepping-down induction). -/
lemma hypergraph_ramsey_two : ∀ (s k r₁ r₂ : ℕ), r₁ + r₂ = k →
    ∃ Q : ℕ, ∀ (col : Finset (Fin Q) → Bool),
      (∃ S : Finset (Fin Q), S.card = r₁ ∧ ∀ e ⊆ S, e.card = s → col e = false) ∨
      (∃ S : Finset (Fin Q), S.card = r₂ ∧ ∀ e ⊆ S, e.card = s → col e = true) := by
  intro s
  induction s with
  | zero =>
    intro k r₁ r₂ _
    refine ⟨max r₁ r₂, fun col => ?_⟩
    cases h0 : col ∅
    · left
      obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (max r₁ r₂)))) (n := r₁) (by simp)
      exact ⟨S, hSc, fun e _ he => by rw [Finset.card_eq_zero.1 he, h0]⟩
    · right
      obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (max r₁ r₂)))) (n := r₂) (by simp)
      exact ⟨S, hSc, fun e _ he => by rw [Finset.card_eq_zero.1 he, h0]⟩
  | succ s ihs =>
    intro k
    induction k with
    | zero =>
      intro r₁ r₂ hk
      exact ⟨0, fun _ => Or.inl ⟨∅, by simp; omega, fun e he hc => by
        rw [Finset.subset_empty.1 he] at hc; simp at hc⟩⟩
    | succ k ihk =>
      intro r₁ r₂ hk
      cases r₁ with
      | zero => exact ⟨0, fun _ => Or.inl ⟨∅, rfl, fun e he hc => by
          rw [Finset.subset_empty.1 he] at hc; simp at hc⟩⟩
      | succ r₁ =>
        cases r₂ with
        | zero => exact ⟨0, fun _ => Or.inr ⟨∅, rfl, fun e he hc => by
            rw [Finset.subset_empty.1 he] at hc; simp at hc⟩⟩
        | succ r₂ =>
          obtain ⟨Q₁, hQ₁⟩ := ihk r₁ (r₂ + 1) (by omega)
          obtain ⟨Q₂, hQ₂⟩ := ihk (r₁ + 1) r₂ (by omega)
          obtain ⟨Q', hQ'⟩ := ihs (Q₁ + Q₂) Q₁ Q₂ rfl
          refine ⟨Q' + 1, fun col => ?_⟩
          let col' : Finset (Fin Q') → Bool := fun e => col (insert 0 (e.map (Fin.succEmb Q')))
          rcases hQ' col' with ⟨T, hTc, hTcol⟩ | ⟨T, hTc, hTcol⟩
          · let f : Fin Q₁ ↪ Fin Q' := (T.orderEmbOfFin hTc).toEmbedding
            have hfT : ∀ x : Fin Q₁, f x ∈ T := fun x => Finset.orderEmbOfFin_mem T hTc x
            let g : Fin Q₁ ↪ Fin (Q' + 1) := f.trans (Fin.succEmb Q')
            have hg0 : ∀ x : Fin Q₁, g x ≠ 0 := fun x => Fin.succ_ne_zero (f x)
            rcases hQ₁ (fun e => col (e.map g)) with ⟨S, hSc, hScol⟩ | ⟨S, hSc, hScol⟩
            · left
              have h0not : (0 : Fin (Q' + 1)) ∉ S.map g := by
                intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_map.1 hm; exact hg0 x hx
              refine ⟨insert 0 (S.map g), by rw [Finset.card_insert_of_notMem h0not,
                Finset.card_map, hSc], fun e he hec => ?_⟩
              by_cases h0 : (0 : Fin (Q' + 1)) ∈ e
              · have hers : e.erase 0 ⊆ S.map g := fun y hy =>
                  (Finset.mem_insert.1 (he (Finset.mem_of_mem_erase hy))).resolve_left
                    (Finset.mem_erase.1 hy).1
                obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage hers
                have heq : e = insert 0 ((e'.map f).map (Fin.succEmb Q')) := by
                  rw [Finset.map_map, show f.trans (Fin.succEmb Q') = g from rfl, he'm,
                    Finset.insert_erase h0]
                rw [heq]
                refine hTcol (e'.map f) (fun y hy => ?_) ?_
                · obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hy; exact hfT x
                · rw [Finset.card_map, he'c, Finset.card_erase_of_mem h0, hec]; rfl
              · have hesub : e ⊆ S.map g := fun y hy =>
                  (Finset.mem_insert.1 (he hy)).resolve_left fun hy0 => h0 (hy0 ▸ hy)
                obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage hesub
                rw [← he'm]; exact hScol e' he'S (he'c.trans hec)
            · right
              refine ⟨S.map g, by rw [Finset.card_map, hSc], fun e he hec => ?_⟩
              obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage he
              rw [← he'm]; exact hScol e' he'S (he'c.trans hec)
          · let f : Fin Q₂ ↪ Fin Q' := (T.orderEmbOfFin hTc).toEmbedding
            have hfT : ∀ x : Fin Q₂, f x ∈ T := fun x => Finset.orderEmbOfFin_mem T hTc x
            let g : Fin Q₂ ↪ Fin (Q' + 1) := f.trans (Fin.succEmb Q')
            have hg0 : ∀ x : Fin Q₂, g x ≠ 0 := fun x => Fin.succ_ne_zero (f x)
            rcases hQ₂ (fun e => col (e.map g)) with ⟨S, hSc, hScol⟩ | ⟨S, hSc, hScol⟩
            · left
              refine ⟨S.map g, by rw [Finset.card_map, hSc], fun e he hec => ?_⟩
              obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage he
              rw [← he'm]; exact hScol e' he'S (he'c.trans hec)
            · right
              have h0not : (0 : Fin (Q' + 1)) ∉ S.map g := by
                intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_map.1 hm; exact hg0 x hx
              refine ⟨insert 0 (S.map g), by rw [Finset.card_insert_of_notMem h0not,
                Finset.card_map, hSc], fun e he hec => ?_⟩
              by_cases h0 : (0 : Fin (Q' + 1)) ∈ e
              · have hers : e.erase 0 ⊆ S.map g := fun y hy =>
                  (Finset.mem_insert.1 (he (Finset.mem_of_mem_erase hy))).resolve_left
                    (Finset.mem_erase.1 hy).1
                obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage hers
                have heq : e = insert 0 ((e'.map f).map (Fin.succEmb Q')) := by
                  rw [Finset.map_map, show f.trans (Fin.succEmb Q') = g from rfl, he'm,
                    Finset.insert_erase h0]
                rw [heq]
                refine hTcol (e'.map f) (fun y hy => ?_) ?_
                · obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hy; exact hfT x
                · rw [Finset.card_map, he'c, Finset.card_erase_of_mem h0, hec]; rfl
              · have hesub : e ⊆ S.map g := fun y hy =>
                  (Finset.mem_insert.1 (he hy)).resolve_left fun hy0 => h0 (hy0 ▸ hy)
                obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage hesub
                rw [← he'm]; exact hScol e' he'S (he'c.trans hec)

/-- Finite hypergraph Ramsey theorem for `c ≥ 1` colors. -/
theorem hypergraph_ramsey : ∀ (s c r : ℕ), 1 ≤ c →
    ∃ Q : ℕ, ∀ (col : Finset (Fin Q) → Fin c),
      ∃ S : Finset (Fin Q), S.card = r ∧ ∃ a : Fin c,
        ∀ e ⊆ S, e.card = s → col e = a := by
  intro s c
  induction c with
  | zero => intro _ h; omega
  | succ c ih =>
    intro r _
    cases c with
    | zero =>
      exact ⟨r, fun col => ⟨Finset.univ, by simp, 0, fun e _ _ => Fin.ext (by omega)⟩⟩
    | succ c =>
      obtain ⟨Q₁, hQ₁⟩ := ih r (Nat.succ_pos c)
      obtain ⟨Q, hQ⟩ := hypergraph_ramsey_two s (r + Q₁) r Q₁ rfl
      refine ⟨Q, fun col => ?_⟩
      rcases hQ (fun e => decide (col e ≠ 0)) with ⟨S, hSc, hS⟩ | ⟨T, hTc, hT⟩
      · exact ⟨S, hSc, 0, fun e he hec => by simpa using hS e he hec⟩
      · let f : Fin Q₁ ↪ Fin Q := (T.orderEmbOfFin hTc).toEmbedding
        have hfT : ∀ x, f x ∈ T := fun x => Finset.orderEmbOfFin_mem T hTc x
        let col₁ : Finset (Fin Q₁) → Fin (c + 1) := fun e =>
          if h : col (e.map f) = 0 then 0 else (col (e.map f)).pred h
        obtain ⟨S, hSc, a, hSa⟩ := hQ₁ col₁
        refine ⟨S.map f, by rw [Finset.card_map, hSc], a.succ, fun e he hec => ?_⟩
        obtain ⟨e', he'S, he'c, he'm⟩ := exists_subset_map_preimage he
        have hne0 : col (e'.map f) ≠ 0 := by
          rw [he'm]; simpa using hT e (fun y hy => by
            obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 (he hy); exact hfT x) hec
        have hpa := hSa e' he'S (he'c.trans hec)
        dsimp [col₁] at hpa
        simp only [hne0, ↓reduceDIte] at hpa
        rw [← he'm, ← hpa, Fin.succ_pred]

/-! ## Section 8: Extracting a robust subfamily (Lemma 4) -/

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
    have hnn : 0 ≤ 2 * f x * ∑ i ∈ s, f i := Nat.zero_le _
    omega

private lemma sum_sq_le_pred_sq_add_one {ι : Type*} {s : Finset ι} (hs : 2 ≤ s.card)
    {e : ι → ℕ} (he : ∀ i ∈ s, 1 ≤ e i) {h : ℕ} (hsum : ∑ i ∈ s, e i = h) :
    ∑ i ∈ s, (e i) ^ 2 ≤ (h - 1) ^ 2 + 1 := by
  let d : ι → ℕ := fun i => e i - 1
  have hd_sum : (∑ i ∈ s, d i) + s.card = h := by
    rw [← hsum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (he i hi)
  have hsq : ∑ i ∈ s, (e i) ^ 2 = (∑ i ∈ s, (d i) ^ 2) + 2 * (∑ i ∈ s, d i) + s.card := by
    have : ∑ i ∈ s, (e i) ^ 2 = ∑ i ∈ s, ((d i) ^ 2 + 2 * d i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Nat.sub_add_cancel (he i hi); dsimp [d]; nlinarith
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := sum_sq_le_sq_sum s d
  set D := ∑ i ∈ s, d i
  set k := s.card
  have hh : 1 ≤ h := by omega
  zify [hh] at hd_sum hsq h1 ⊢
  nlinarith

/-- Property 1 of robustness follows once every remaining leaf class has weight at least `H_h / 2`
in an admissible family (for `h ≥ 2` and `2 h^2 ≤ η`). -/
private lemma robust_leaf_disjoint (H : Host) (T : BipTree) {η : ℕ}
    (hT : 2 ≤ T.edges) (hη : 2 * T.edges ^ 2 ≤ η)
    {F F₀ : Finset (T.V → H.V)} (hsub : F ⊆ F₀) (hAdm : IsAdmissible H T η F₀)
    (hHalf : ∀ φ ∈ F, threshold η T.edges / 2 ≤ famWeight H T (T.leafClass F (T.leafVec φ))) :
    ∀ φ ∈ F, ∃ C : Finset (T.V → H.V), C ⊆ T.leafClass F (T.leafVec φ) ∧ C.card = η ∧
      (C : Set (T.V → H.V)).Pairwise fun ψ₁ ψ₂ =>
        ∀ u₁ u₂, ¬ T.IsLeaf u₁ → ¬ T.IsLeaf u₂ → ψ₁ u₁ ≠ ψ₂ u₂ := by
  classical
  intro φ₀ hφ₀
  let y := T.leafVec φ₀
  let K := T.leafClass F y
  let good : Finset (T.V → H.V) → Prop := fun C =>
    (C : Set (T.V → H.V)).Pairwise fun ψ₁ ψ₂ =>
      ∀ u₁ u₂, ¬ T.IsLeaf u₁ → ¬ T.IsLeaf u₂ → ψ₁ u₁ ≠ ψ₂ u₂
  let cands := K.powerset.filter good
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.empty_subset _), by simp [good]⟩⟩
  obtain ⟨C, hCm, hCmax⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  obtain ⟨hCK, hCgood⟩ := Finset.mem_filter.1 hCm
  rw [Finset.mem_powerset] at hCK
  by_cases hCge : η ≤ C.card
  · obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq hCge
    exact ⟨C', hC'C.trans hCK, hC'card, hCgood.mono hC'C⟩
  · exfalso
    have hClt : C.card < η := Nat.lt_of_not_ge hCge
    have hη_pos : 0 < η := lt_of_le_of_lt (Nat.zero_le _) hClt
    have hTpos : 0 < T.edges := by omega
    let nonleaves : Finset T.V := Finset.univ.filter T.IsNonleaf
    let W : Finset H.V := C.biUnion fun ψ => nonleaves.image ψ
    have hhit : ∀ φ ∈ K, ∃ u ∈ nonleaves, φ u ∈ W := by
      intro φ hφK
      by_contra hmiss
      push Not at hmiss
      obtain ⟨u₀, hu₀⟩ := T.exists_nonleaf hT
      have hφnotC : φ ∉ C := fun hφC =>
        hmiss u₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀⟩)
          (Finset.mem_biUnion.2 ⟨φ, hφC, Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀⟩)⟩)
      have hins_good : good (insert φ C) := by
        intro ψ₁ hψ₁ ψ₂ hψ₂ hne u₁ u₂ hu₁ hu₂ heq
        have hu₁' : u₁ ∈ nonleaves := Finset.mem_filter.2 ⟨Finset.mem_univ _, (T.not_isLeaf_iff hTpos).1 hu₁⟩
        have hu₂' : u₂ ∈ nonleaves := Finset.mem_filter.2 ⟨Finset.mem_univ _, (T.not_isLeaf_iff hTpos).1 hu₂⟩
        rcases Finset.mem_insert.1 hψ₁ with rfl | h1 <;> rcases Finset.mem_insert.1 hψ₂ with rfl | h2
        · exact hne rfl
        · exact hmiss u₁ hu₁' (heq ▸ Finset.mem_biUnion.2 ⟨ψ₂, h2, Finset.mem_image_of_mem _ hu₂'⟩)
        · exact hmiss u₂ hu₂' (heq.symm ▸ Finset.mem_biUnion.2 ⟨ψ₁, h1, Finset.mem_image_of_mem _ hu₁'⟩)
        · exact hCgood h1 h2 hne u₁ u₂ hu₁ hu₂ heq
      have hle := hCmax (insert φ C) (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset_iff.2 ⟨hφK, hCK⟩), hins_good⟩)
      rw [Finset.card_insert_of_notMem hφnotC] at hle
      omega
    have hpair_le : ∀ u ∈ nonleaves, ∀ v ∈ W,
        famWeight H T (K.filter fun φ => φ u = v) ≤ (η : ℝ) ^ ((T.edges - 1) ^ 2 + 1) := by
      intro u huNL v _
      have hu : T.IsNonleaf u := (Finset.mem_filter.1 huNL).2
      let nbr := T.graph.neighborFinset u
      let Bsub : nbr → BipTree := fun w => T.branchSub u w.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 w.2)
      let yw : ∀ w : nbr, (Bsub w).Leaf → H.V := fun w x =>
        if hx : x.1.1 = u then v
        else y ⟨x.1.1, ((T.branchSub_isLeaf_iff ((SimpleGraph.mem_neighborFinset _ _ _).1 w.2) x.1).1
          x.2).resolve_left hx⟩
      let Lw : ∀ w : nbr, Finset ((Bsub w).V → H.V) := fun w =>
        (Bsub w).leafClass (restrictFam (T.branch u w.1) F) (yw w)
      have hLw_le : ∀ w : nbr, famWeight H (Bsub w) (Lw w) ≤ threshold η (Bsub w).edges := by
        intro w
        by_cases hem : (Lw w).Nonempty
        · obtain ⟨ψ, hψ⟩ := hem
          obtain ⟨hψF, hψy⟩ := Finset.mem_filter.1 hψ
          obtain ⟨φ, hφF, rfl⟩ := Finset.mem_image.1 hψF
          have huw : T.graph.Adj u w.1 := (SimpleGraph.mem_neighborFinset _ _ _).1 w.2
          have hlt := hAdm.2 u hu w.1 huw φ (hsub hφF)
          have hsubL : Lw w ⊆ (Bsub w).leafClass (restrictFam (T.branch u w.1) F₀)
              ((Bsub w).leafVec (restrictMap (T.branch u w.1) φ)) := by
            intro g hg
            obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
            exact Finset.mem_filter.2 ⟨Finset.image_subset_image hsub hg1, hg2.trans hψy.symm⟩
          exact (famWeight_mono hsubL).trans hlt.le
        · rw [Finset.not_nonempty_iff_eq_empty.1 hem]
          simp only [famWeight, Finset.sum_empty, threshold]
          positivity
      let C_uv := K.filter fun φ => φ u = v
      let toTup : (T.V → H.V) → (∀ w : nbr, (Bsub w).V → H.V) :=
        fun φ w => restrictMap (T.branch u w.1) φ
      let tupSet : Finset (∀ w : nbr, (Bsub w).V → H.V) := Fintype.piFinset Lw
      have hmaps : ∀ φ ∈ C_uv, toTup φ ∈ tupSet := by
        intro φ hφ
        obtain ⟨hφK, hφu⟩ := Finset.mem_filter.1 hφ
        obtain ⟨hφF, hφy⟩ := Finset.mem_filter.1 hφK
        rw [Fintype.mem_piFinset]
        intro w
        refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hφF, funext fun x => ?_⟩
        dsimp only [toTup, BipTree.leafVec, restrictMap, yw]
        split_ifs with hx
        · rw [hx, hφu]
        · exact congrFun hφy ⟨x.1.1, _⟩
      have hinj : ∀ φ₁ ∈ C_uv, ∀ φ₂ ∈ C_uv, toTup φ₁ = toTup φ₂ → φ₁ = φ₂ := by
        intro φ₁ h₁ φ₂ h₂ heq
        funext z
        by_cases hzu : z = u
        · rw [hzu, (Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2]
        · obtain ⟨w, huw, hzw⟩ := T.exists_branch_of_ne hzu
          let w' : nbr := ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 huw⟩
          exact congrFun (congrFun heq w') ⟨z, hzw⟩
      have hprod_sum : ∑ g : ∀ w : nbr, ↥(Lw w), ∏ w : nbr, treeWeight H (Bsub w) (g w).1 =
          ∏ w : nbr, famWeight H (Bsub w) (Lw w) := by
        rw [← Fintype.prod_sum (f := fun (w : nbr) (ψ : ↥(Lw w)) => treeWeight H (Bsub w) ψ.1)]
        refine Finset.prod_congr rfl fun w _ => ?_
        rw [famWeight, Finset.sum_coe_sort (Lw w)]
      have hsum_e : ∑ w : nbr, (Bsub w).edges = T.edges := by
        rw [show (∑ w : nbr, (Bsub w).edges) = ∑ w ∈ nbr, ((T.branch u w).card - 1) by
          rw [← Finset.sum_coe_sort nbr]
          exact Finset.sum_congr rfl fun w _ => by
            change Fintype.card (T.branch u w.1) - 1 = _; rw [Fintype.card_coe]]
        exact T.sum_branch_edges u
      have hsq_e : ∑ w : nbr, (Bsub w).edges ^ 2 ≤ (T.edges - 1) ^ 2 + 1 := by
        refine sum_sq_le_pred_sq_add_one ?_ ?_ hsum_e
        · rw [Finset.card_univ, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
          exact hu
        · intro w _; exact T.branchSub_edges_pos ((SimpleGraph.mem_neighborFinset _ _ _).1 w.2)
      let toTup' : C_uv → (∀ w : nbr, ↥(Lw w)) := fun φ w =>
        ⟨toTup φ.1 w, (Fintype.mem_piFinset.1 (hmaps φ.1 φ.2)) w⟩
      have hinj' : ∀ a ∈ C_uv.attach, ∀ b ∈ C_uv.attach, toTup' a = toTup' b → a = b := by
        intro a _ b _ heq
        exact Subtype.ext (hinj a.1 a.2 b.1 b.2 (funext fun w => congrArg Subtype.val (congrFun heq w)))
      have hsum_C_le : ∑ φ ∈ C_uv, ∏ w : nbr, treeWeight H (Bsub w) (toTup φ w) ≤
          ∑ g : ∀ w : nbr, ↥(Lw w), ∏ w : nbr, treeWeight H (Bsub w) (g w).1 := by
        rw [← Finset.sum_attach C_uv (fun φ => ∏ w : nbr, treeWeight H (Bsub w) (toTup φ w))]
        calc _ = ∑ g ∈ C_uv.attach.image toTup', ∏ w : nbr, treeWeight H (Bsub w) (g w).1 :=
              (Finset.sum_image hinj').symm
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ =>
              Finset.prod_nonneg fun _ _ => treeWeight_nonneg H _ _
      calc famWeight H T C_uv
          ≤ ∑ φ ∈ C_uv, ∏ w : nbr, treeWeight H (Bsub w) (toTup φ w) := by
            refine Finset.sum_le_sum fun φ _ => ?_
            have hs := treeWeight_split_le H T hu φ
            exact hs.trans_eq rfl
        _ ≤ ∑ g : ∀ w : nbr, ↥(Lw w), ∏ w : nbr, treeWeight H (Bsub w) (g w).1 := hsum_C_le
        _ = ∏ w : nbr, famWeight H (Bsub w) (Lw w) := hprod_sum
        _ ≤ ∏ w : nbr, threshold η (Bsub w).edges := by
            have hpl : ∀ (s : Finset nbr), ∏ w ∈ s, famWeight H (Bsub w) (Lw w) ≤
                ∏ w ∈ s, threshold η (Bsub w).edges := by
              intro s; induction s using Finset.induction with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hLw_le a) ih
                  (Finset.prod_nonneg fun _ _ => famWeight_nonneg H _ _)
                  (by dsimp [threshold]; positivity)
            exact hpl Finset.univ
        _ = (η : ℝ) ^ (∑ w : nbr, (Bsub w).edges ^ 2) := by
            simp only [threshold, Finset.prod_pow_eq_pow_sum]
        _ ≤ (η : ℝ) ^ ((T.edges - 1) ^ 2 + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast hη_pos) hsq_e
    have hK_le : famWeight H T K ≤
        ∑ u ∈ nonleaves, ∑ v ∈ W, famWeight H T (K.filter fun φ => φ u = v) := by
      calc famWeight H T K
          ≤ ∑ φ ∈ K, ∑ u ∈ nonleaves, ∑ v ∈ W, if φ u = v then treeWeight H T φ else 0 := by
            refine Finset.sum_le_sum fun φ hφK => ?_
            obtain ⟨u, hu, hvu⟩ := hhit φ hφK
            have hinner : treeWeight H T φ ≤ ∑ v ∈ W, if φ u = v then treeWeight H T φ else 0 :=
              Finset.single_le_sum (f := fun v => if φ u = v then treeWeight H T φ else 0)
                (fun _ _ => by split_ifs <;> [exact treeWeight_nonneg H T φ; exact le_rfl]) hvu
                |>.trans_eq' (by simp)
            exact hinner.trans (Finset.single_le_sum
              (f := fun u => ∑ v ∈ W, if φ u = v then treeWeight H T φ else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by
                split_ifs <;> [exact treeWeight_nonneg H T φ; exact le_rfl]) hu)
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
    have hNL_card : nonleaves.card ≤ T.edges - 1 := by
      have : Nontrivial T.V := Fintype.one_lt_card_iff_nontrivial.1 (by have := T.edges_add_one; omega)
      obtain ⟨l₁, l₂, hne, hl₁, hl₂⟩ := T.isTree.exists_ne_and_degree_eq_one
      have hdisj : Disjoint nonleaves {l₁, l₂} := Finset.disjoint_left.2 fun u hu1 hu2 => by
        have hgt := (Finset.mem_filter.1 hu1).2
        rcases Finset.mem_insert.1 hu2 with rfl | h2
        · dsimp [BipTree.IsNonleaf] at hgt; omega
        · rw [Finset.mem_singleton.1 h2] at hgt; dsimp [BipTree.IsNonleaf] at hgt; omega
      have hle := Finset.card_le_univ (nonleaves ∪ {l₁, l₂})
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne] at hle
      have := T.edges_add_one; omega
    have hW_card : W.card ≤ η * (T.edges - 1) := by
      calc W.card ≤ ∑ ψ ∈ C, (nonleaves.image ψ).card := Finset.card_biUnion_le
        _ ≤ ∑ _ψ ∈ C, nonleaves.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = C.card * nonleaves.card := by simp
        _ ≤ η * (T.edges - 1) := Nat.mul_le_mul hClt.le hNL_card
    have hbound : famWeight H T K ≤
        ((T.edges - 1 : ℕ) : ℝ) * (((η * (T.edges - 1) : ℕ) : ℝ)) *
          (η : ℝ) ^ ((T.edges - 1) ^ 2 + 1) := by
      calc famWeight H T K
          ≤ ∑ _u ∈ nonleaves, ∑ _v ∈ W, (η : ℝ) ^ ((T.edges - 1) ^ 2 + 1) :=
            hK_le.trans (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair_le u hu v hv)
        _ = (nonleaves.card : ℝ) * (W.card : ℝ) * (η : ℝ) ^ ((T.edges - 1) ^ 2 + 1) := by
            simp [mul_assoc]
        _ ≤ _ := by
            gcongr
    have hnat : 2 * ((T.edges - 1) * (η * (T.edges - 1))) * η ^ ((T.edges - 1) ^ 2 + 1) <
        η ^ (T.edges ^ 2) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hT
      have hT_eq : T.edges = m + 2 := hm
      rw [hT_eq] at hη ⊢
      have hm1 : m + 2 - 1 = m + 1 := rfl
      rw [hm1]
      have hlt_coeff : 2 * ((m + 1) * (m + 1)) < η := by nlinarith
      have hsq_pos : 1 ≤ (m + 2) ^ 2 := by nlinarith
      have hexp : (m + 1) ^ 2 + 2 ≤ (m + 2) ^ 2 - 1 := by
        zify [hsq_pos]; nlinarith
      have hpow1 : η ^ ((m + 1) ^ 2 + 2) ≤ η ^ ((m + 2) ^ 2 - 1) :=
        Nat.pow_le_pow_right hη_pos hexp
      have hpow_pos : 0 < η ^ ((m + 2) ^ 2 - 1) := Nat.pow_pos hη_pos
      have hpow_eq : η * η ^ ((m + 2) ^ 2 - 1) = η ^ ((m + 2) ^ 2) := by
        rw [← pow_succ', Nat.sub_add_cancel hsq_pos]
      calc 2 * ((m + 1) * (η * (m + 1))) * η ^ ((m + 1) ^ 2 + 1)
          = (2 * ((m + 1) * (m + 1))) * (η * η ^ ((m + 1) ^ 2 + 1)) := by ring
        _ = (2 * ((m + 1) * (m + 1))) * η ^ ((m + 1) ^ 2 + 2) := by
            rw [← pow_succ']
        _ ≤ (2 * ((m + 1) * (m + 1))) * η ^ ((m + 2) ^ 2 - 1) :=
            Nat.mul_le_mul_left _ hpow1
        _ < η * η ^ ((m + 2) ^ 2 - 1) := Nat.mul_lt_mul_of_pos_right hlt_coeff hpow_pos
        _ = η ^ ((m + 2) ^ 2) := hpow_eq
    have hreal : 2 * (((T.edges - 1 : ℕ) : ℝ) * (((η * (T.edges - 1) : ℕ) : ℝ)) *
        (η : ℝ) ^ ((T.edges - 1) ^ 2 + 1)) < threshold η T.edges := by
      dsimp [threshold]
      rw [← mul_assoc]
      exact_mod_cast hnat
    have hge := hHalf φ₀ hφ₀
    linarith

/-- Lemma 4 (`lem:robust`): every admissible family of copies on an `h`-edge tree (`h ≥ 2`)
whose occurring leaf classes are all heavy contains an `η`-robust subfamily after removing
weight at most `2 c_T η Z_T / b` (for `2 h^2 ≤ η`). -/
theorem lem_robust (H : Host) (T : BipTree) {η : ℕ}
    (hT : 2 ≤ T.edges) (hη : 2 * T.edges ^ 2 ≤ η)
    {F₀ : Finset (T.V → H.V)} (hAdm : IsAdmissible H T η F₀)
    (hHeavy : ∀ φ ∈ F₀, IsHeavy H T η F₀ (T.leafVec φ)) :
    ∃ F' ⊆ F₀, IsRobust H T η F' ∧
      famWeight H T (F₀ \ F') ≤ 2 * (T.numExtPairs : ℝ) * (η : ℝ) * treeNorm H T / H.b := by
  classical
  let P : Finset (Finset T.V × Finset T.V) := Finset.univ.filter T.IsExtPair
  have hPcard : P.card = T.numExtPairs := by
    simp only [P, BipTree.numExtPairs]
  let Inv : Finset (T.V → H.V) → Finset (T.V → H.V) →
      (∀ p : Finset T.V × Finset T.V, Finset (p.1 → H.V)) → Prop :=
    fun F K used =>
      F ⊆ F₀ ∧ K ⊆ F₀ ∧ Disjoint F K ∧
      (∀ φ ∈ F, T.leafClass F₀ (T.leafVec φ) ⊆ F ∪ K) ∧
      famWeight H T (F₀ \ (F ∪ K)) ≤
        famWeight H T (K.filter fun φ => T.leafClass F (T.leafVec φ) = ∅) ∧
      (∀ p (hp : T.IsExtPair p), ∀ f ∈ used p,
        IsSideHom H (T.sub p.1 hp.1) f ∧ ∀ φ ∈ F, restrictMap p.1 φ ≠ f) ∧
      famWeight H T K ≤ ∑ p ∈ P.attach,
        ((η : ℝ) / H.b * treeNorm H T) *
          ∑ f ∈ used p.1, treeWeight H (T.sub p.1.1 (Finset.mem_filter.1 p.2).2.1) f /
            treeNorm H (T.sub p.1.1 (Finset.mem_filter.1 p.2).2.1)
  have hstep : ∀ n (F K : Finset (T.V → H.V)) (used : ∀ p : Finset T.V × Finset T.V, Finset (p.1 → H.V)),
      F.card ≤ n → Inv F K used →
      ∃ F' K' used', Inv F' K' used' ∧
        (∀ p ∈ P, ∀ φ ∈ F',
          η ≤ (restrictFam p.2 (F'.filter fun ψ => restrictMap p.1 ψ = restrictMap p.1 φ)).card) ∧
        (∀ φ ∈ F', threshold η T.edges / 2 ≤ famWeight H T (T.leafClass F' (T.leafVec φ))) := by
    intro n
    induction n with
    | zero =>
      intro F K used hcard hInv
      have hFe : F = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      subst hFe
      exact ⟨∅, K, used, hInv, by simp, by simp⟩
    | succ n ih =>
      intro F K used hcard hInv
      rcases hInv with ⟨hFF₀, hKF₀, hdisj, hcl_sub, hdrop, hused, hKwt⟩
      by_cases hext : ∃ p ∈ P, ∃ φ ∈ F,
          (restrictFam p.2 (F.filter fun ψ => restrictMap p.1 ψ = restrictMap p.1 φ)).card < η
      · obtain ⟨p, hpP, φ, hφF, hlt⟩ := hext
        have hp : T.IsExtPair p := (Finset.mem_filter.1 hpP).2
        let f := restrictMap p.1 φ
        let R := F.filter fun ψ => restrictMap p.1 ψ = f
        have hφR : φ ∈ R := Finset.mem_filter.2 ⟨hφF, rfl⟩
        have hRF : R ⊆ F := Finset.filter_subset _ _
        let F' := F \ R
        let K' := K ∪ R
        have hF'card : F'.card ≤ n := by
          have hpos : 0 < R.card := Finset.card_pos.2 ⟨φ, hφR⟩
          have hs := Finset.card_sdiff_add_card_eq_card hRF
          dsimp only [F']; omega
        have hfnot : f ∉ used p := fun hfm => (hused p hp f hfm).2 φ hφF rfl
        let used' : ∀ q : Finset T.V × Finset T.V, Finset (q.1 → H.V) := fun q =>
          if h : q = p then h ▸ insert f (used p) else used q
        have hF'K' : F' ∪ K' = F ∪ K := by
          ext ψ; simp only [F', K', Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, _⟩ | h1 | h1) <;> [exact Or.inl h1; exact Or.inr h1; exact Or.inl (hRF h1)]
          · rintro (h1 | h1)
            · by_cases hR : ψ ∈ R
              · exact Or.inr (Or.inr hR)
              · exact Or.inl ⟨h1, hR⟩
            · exact Or.inr (Or.inl h1)
        have hRwt : famWeight H T R ≤ ((η : ℝ) / H.b * treeNorm H T) *
            (treeWeight H (T.sub p.1 hp.1) f / treeNorm H (T.sub p.1 hp.1)) := by
          let B := restrictFam p.2 R
          have hfhom : IsSideHom H (T.sub p.1 hp.1) f := (hAdm.1 φ (hFF₀ hφF)).1.restrict hp.1
          have hB : ∀ g ∈ B, IsSideHom H (T.sub p.2 hp.2.1) g ∧
              (fun x : p.1 => g ⟨x.1, hp.2.2.1 x.2⟩) = f := by
            intro g hg
            obtain ⟨ψ, hψR, rfl⟩ := Finset.mem_image.1 hg
            exact ⟨(hAdm.1 ψ (hFF₀ (hRF hψR))).1.restrict hp.2.1, (Finset.mem_filter.1 hψR).2⟩
          have h1 := famWeight_restrict_le H T hp.2.1 (F := R)
            (fun ψ hψ => (hAdm.1 ψ (hFF₀ (hRF hψ))).1) B
          have hRf : R.filter (fun ψ => restrictMap p.2 ψ ∈ B) = R := by
            ext ψ; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            exact Finset.mem_image_of_mem _
          rw [hRf] at h1
          have h2 := famWeight_ext_set_le H T hp hfhom hB
          have hB_le : (B.card : ℝ) / H.b ≤ (η : ℝ) / H.b :=
            div_le_div_of_nonneg_right (Nat.cast_le.2 hlt.le) H.hb.le
          have h3 : famWeight H T R / treeNorm H T ≤
              ((η : ℝ) / H.b) * (treeWeight H (T.sub p.1 hp.1) f / treeNorm H (T.sub p.1 hp.1)) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_right hB_le
              (div_nonneg (treeWeight_nonneg H _ _) (treeNorm_pos H _).le)))
          have := (div_le_iff₀ (treeNorm_pos H T)).1 h3
          linarith
        have hdisjKR : Disjoint K R := hdisj.symm.mono_right hRF
        have hused_sum : ∑ q ∈ P.attach,
            ((η : ℝ) / H.b * treeNorm H T) *
              ∑ g ∈ used' q.1, treeWeight H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) g /
                treeNorm H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) =
            (∑ q ∈ P.attach,
              ((η : ℝ) / H.b * treeNorm H T) *
                ∑ g ∈ used q.1, treeWeight H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) g /
                  treeNorm H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1)) +
            ((η : ℝ) / H.b * treeNorm H T) *
              (treeWeight H (T.sub p.1 hp.1) f / treeNorm H (T.sub p.1 hp.1)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_attach P ⟨p, hpP⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_attach P ⟨p, hpP⟩)]
          have hrest : ∑ q ∈ P.attach.erase ⟨p, hpP⟩,
              ((η : ℝ) / H.b * treeNorm H T) *
                ∑ g ∈ used' q.1, treeWeight H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) g /
                  treeNorm H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) =
              ∑ q ∈ P.attach.erase ⟨p, hpP⟩,
                ((η : ℝ) / H.b * treeNorm H T) *
                  ∑ g ∈ used q.1, treeWeight H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) g /
                    treeNorm H (T.sub q.1.1 (Finset.mem_filter.1 q.2).2.1) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hne : q.1 ≠ p := fun h => (Finset.mem_erase.1 hq).1 (Subtype.ext h)
            simp [used', hne]
          rw [hrest]
          have hself : used' p = insert f (used p) := by simp [used']
          dsimp only
          rw [hself, Finset.sum_insert hfnot]
          ring
        refine ih F' K' used' hF'card ⟨(Finset.sdiff_subset).trans hFF₀,
          Finset.union_subset hKF₀ (hRF.trans hFF₀),
          Finset.disjoint_union_right.2 ⟨hdisj.mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩,
          fun ψ hψ => (hcl_sub ψ (Finset.mem_sdiff.1 hψ).1).trans hF'K'.symm.subset, ?_, ?_, ?_⟩
        · rw [hF'K']
          refine hdrop.trans (famWeight_mono fun ψ hψ => ?_)
          obtain ⟨hψK, hψe⟩ := Finset.mem_filter.1 hψ
          refine Finset.mem_filter.2 ⟨Finset.mem_union_left R hψK, ?_⟩
          exact Finset.subset_empty.1 ((Finset.filter_subset_filter _ Finset.sdiff_subset).trans hψe.subset)
        · intro q hq g hg
          by_cases hqp : q = p
          · subst hqp
            simp only [used', ↓reduceDIte, Finset.mem_insert] at hg
            rcases hg with rfl | hgm
            · exact ⟨(hAdm.1 φ (hFF₀ hφF)).1.restrict hq.1, fun ψ hψ hres =>
                (Finset.mem_sdiff.1 hψ).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hψ).1, hres⟩)⟩
            · exact ⟨(hused q hq g hgm).1, fun ψ hψ =>
                (hused q hq g hgm).2 ψ (Finset.mem_sdiff.1 hψ).1⟩
          · simp only [used', hqp, ↓reduceDIte] at hg
            exact ⟨(hused q hq g hg).1, fun ψ hψ =>
              (hused q hq g hg).2 ψ (Finset.mem_sdiff.1 hψ).1⟩
        · rw [hused_sum, show famWeight H T K' = famWeight H T K + famWeight H T R from
            Finset.sum_union hdisjKR]
          linarith
      · by_cases hlt_cl : ∃ φ ∈ F,
            famWeight H T (T.leafClass F (T.leafVec φ)) < threshold η T.edges / 2
        · obtain ⟨φ, hφF, hcl_lt⟩ := hlt_cl
          let y := T.leafVec φ
          let C := T.leafClass F y
          have hφC : φ ∈ C := Finset.mem_filter.2 ⟨hφF, rfl⟩
          have hCF : C ⊆ F := Finset.filter_subset _ _
          let F' := F \ C
          have hF'card : F'.card ≤ n := by
            have hpos : 0 < C.card := Finset.card_pos.2 ⟨φ, hφC⟩
            have hs := Finset.card_sdiff_add_card_eq_card hCF
            dsimp only [F']; omega
          have hpart_y : T.leafClass F₀ y = C ∪ T.leafClass K y := by
            ext ψ
            simp only [C, BipTree.leafClass, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2⟩
              rcases Finset.mem_union.1 (hcl_sub φ hφF (Finset.mem_filter.2 ⟨h1, h2⟩)) with h | h
              · exact Or.inl ⟨h, h2⟩
              · exact Or.inr ⟨h, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨hFF₀ h1, h2⟩
              · exact ⟨hKF₀ h1, h2⟩
          have hdisj_CK : Disjoint C (T.leafClass K y) :=
            hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hhv : threshold η T.edges ≤ famWeight H T C + famWeight H T (T.leafClass K y) := by
            have := hHeavy φ (hFF₀ hφF)
            rw [IsHeavy, hpart_y] at this
            simpa [famWeight, Finset.sum_union hdisj_CK] using this
          have hC_le_Ky : famWeight H T C ≤ famWeight H T (T.leafClass K y) := by linarith
          have hsdiff_eq : F₀ \ (F' ∪ K) = (F₀ \ (F ∪ K)) ∪ C := by
            ext ψ; simp only [F', Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hC : ψ ∈ C
              · exact Or.inr hC
              · exact Or.inl ⟨h1, by rintro (hF | hK); exact h2 (Or.inl ⟨hF, hC⟩); exact h2 (Or.inr hK)⟩
            · rintro (⟨h1, h2⟩ | hC)
              · exact ⟨h1, by rintro (⟨hF, _⟩ | hK); exact h2 (Or.inl hF); exact h2 (Or.inr hK)⟩
              · exact ⟨hFF₀ (hCF hC), by
                  rintro (⟨_, hnC⟩ | hK); exact hnC hC
                  exact Finset.disjoint_left.1 hdisj (hCF hC) hK⟩
          have hdisj_dC : Disjoint (F₀ \ (F ∪ K)) C :=
            Finset.disjoint_left.2 fun ψ h1 h2 =>
              (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_left K (hCF h2))
          have hK_sub : (K.filter fun ψ => T.leafClass F (T.leafVec ψ) = ∅) ∪ T.leafClass K y ⊆
              K.filter fun ψ => T.leafClass F' (T.leafVec ψ) = ∅ := by
            intro ψ hψ
            rcases Finset.mem_union.1 hψ with h1 | h2
            · obtain ⟨hψK, hψe⟩ := Finset.mem_filter.1 h1
              exact Finset.mem_filter.2 ⟨hψK, Finset.subset_empty.1
                ((Finset.filter_subset_filter _ Finset.sdiff_subset).trans hψe.subset)⟩
            · obtain ⟨hψK, hψy⟩ := Finset.mem_filter.1 h2
              refine Finset.mem_filter.2 ⟨hψK, Finset.eq_empty_iff_forall_notMem.2 fun χ hχ => ?_⟩
              obtain ⟨hχF', hχy⟩ := Finset.mem_filter.1 hχ
              exact (Finset.mem_sdiff.1 hχF').2 (Finset.mem_filter.2
                ⟨(Finset.mem_sdiff.1 hχF').1, hχy.trans hψy⟩)
          have hdisj_KK : Disjoint (K.filter fun ψ => T.leafClass F (T.leafVec ψ) = ∅)
              (T.leafClass K y) :=
            Finset.disjoint_left.2 fun ψ h1 h2 => by
              have he := (Finset.mem_filter.1 h1).2
              rw [(Finset.mem_filter.1 h2).2] at he
              exact Finset.notMem_empty φ (he ▸ hφC)
          refine ih F' K used hF'card ⟨Finset.sdiff_subset.trans hFF₀, hKF₀,
            hdisj.mono_left Finset.sdiff_subset, ?_, ?_, ?_, hKwt⟩
          · intro ψ hψF' χ hχ
            have hχFK := hcl_sub ψ (Finset.mem_sdiff.1 hψF').1 hχ
            rcases Finset.mem_union.1 hχFK with hχF | hχK
            · refine Finset.mem_union_left K (Finset.mem_sdiff.2 ⟨hχF, fun hχC => ?_⟩)
              exact (Finset.mem_sdiff.1 hψF').2 (Finset.mem_filter.2
                ⟨(Finset.mem_sdiff.1 hψF').1,
                  (Finset.mem_filter.1 hχ).2.symm.trans (Finset.mem_filter.1 hχC).2⟩)
            · exact Finset.mem_union_right F' hχK
          · rw [hsdiff_eq, show famWeight H T ((F₀ \ (F ∪ K)) ∪ C) =
              famWeight H T (F₀ \ (F ∪ K)) + famWeight H T C from Finset.sum_union hdisj_dC]
            calc _ ≤ famWeight H T (K.filter fun ψ => T.leafClass F (T.leafVec ψ) = ∅) +
                      famWeight H T (T.leafClass K y) := by linarith
              _ = famWeight H T ((K.filter fun ψ => T.leafClass F (T.leafVec ψ) = ∅) ∪
                    T.leafClass K y) := (Finset.sum_union hdisj_KK).symm
              _ ≤ _ := famWeight_mono hK_sub
          · intro p hp f hf
            exact ⟨(hused p hp f hf).1, fun ψ hψ =>
              (hused p hp f hf).2 ψ (Finset.mem_sdiff.1 hψ).1⟩
        · push Not at hext hlt_cl
          exact ⟨F, K, used, ⟨hFF₀, hKF₀, hdisj, hcl_sub, hdrop, hused, hKwt⟩, hext, hlt_cl⟩
  obtain ⟨F', K', used', ⟨hFF₀, hKF₀, hdisj, _, hdrop, hused, hKwt⟩, hext, hhalf⟩ :=
    hstep F₀.card F₀ ∅ (fun _ => ∅) le_rfl
      ⟨le_rfl, Finset.empty_subset _, Finset.disjoint_empty_right _,
        fun _ _ => (Finset.filter_subset _ _).trans (Finset.subset_union_left),
        by simp [famWeight], by simp, by simp [famWeight]⟩
  have hK_bound : famWeight H T K' ≤ (T.numExtPairs : ℝ) * (η : ℝ) * treeNorm H T / H.b := by
    calc famWeight H T K'
        ≤ ∑ p ∈ P.attach, ((η : ℝ) / H.b * treeNorm H T) * 1 := by
          refine hKwt.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by
            exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) H.hb.le) (treeNorm_pos H T).le))
          have hp : T.IsExtPair p.1 := (Finset.mem_filter.1 p.2).2
          rw [← Finset.sum_div, div_le_one (treeNorm_pos H _), ← sum_treeWeight_eq_treeNorm H (T.sub p.1.1 hp.1)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf =>
            mem_sideHomFinset.2 (hused p.1 hp f hf).1) (fun _ _ _ => treeWeight_nonneg H _ _)
      _ = (P.card : ℝ) * ((η : ℝ) / H.b * treeNorm H T) := by simp
      _ = (T.numExtPairs : ℝ) * (η : ℝ) * treeNorm H T / H.b := by rw [hPcard]; ring
  have hsdiff : F₀ \ F' = (F₀ \ (F' ∪ K')) ∪ K' := by
    ext ψ; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hK : ψ ∈ K'
      · exact Or.inr hK
      · exact Or.inl ⟨h1, by rintro (h | h) <;> contradiction⟩
    · rintro (⟨h1, h2⟩ | hK)
      · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact ⟨hKF₀ hK, fun h => Finset.disjoint_left.1 hdisj h hK⟩
  have hdisj_dK : Disjoint (F₀ \ (F' ∪ K')) K' :=
    Finset.disjoint_left.2 fun ψ h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_right _ h2)
  refine ⟨F', hFF₀, ⟨fun φ hφ => hAdm.1 φ (hFF₀ hφ),
    robust_leaf_disjoint H T hT hη hFF₀ hAdm hhalf,
    fun S S' hp φ hφ => hext (S, S') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩) φ hφ⟩, ?_⟩
  rw [hsdiff, show famWeight H T ((F₀ \ (F' ∪ K')) ∪ K') =
    famWeight H T (F₀ \ (F' ∪ K')) + famWeight H T K' from Finset.sum_union hdisj_dK]
  have hdrop' : famWeight H T (F₀ \ (F' ∪ K')) ≤ famWeight H T K' :=
    hdrop.trans (famWeight_mono (Finset.filter_subset _ _))
  have hmul : 2 * (T.numExtPairs : ℝ) * (η : ℝ) * treeNorm H T / H.b =
      2 * ((T.numExtPairs : ℝ) * (η : ℝ) * treeNorm H T / H.b) := by ring
  linarith

/-! ## Section 9: Greedy subtree extension and moving a leaf (Section 2.3) -/

/-- From robustness property 1, pick a copy with the same leaves whose interior avoids `W`. -/
lemma IsRobust.exists_avoid_interior {H : Host} {T : BipTree} {η : ℕ} {F : Finset (T.V → H.V)}
    (hR : IsRobust H T η F) {φ : T.V → H.V} (hφ : φ ∈ F) {W : Finset H.V} (hW : W.card < η) :
    ∃ ψ ∈ F, T.leafVec ψ = T.leafVec φ ∧ ∀ u : T.V, ¬ T.IsLeaf u → ψ u ∉ W := by
  classical
  obtain ⟨C, hCsub, hCcard, hCpw⟩ := hR.2.1 φ hφ
  let bad := C.filter fun ψ => ∃ u : T.V, ¬ T.IsLeaf u ∧ ψ u ∈ W
  have hbad_le : bad.card ≤ W.card := by
    let pick : (T.V → H.V) → H.V := fun ψ =>
      if h : ∃ u : T.V, ¬ T.IsLeaf u ∧ ψ u ∈ W then ψ (Classical.choose h) else φ (Classical.choice T.nonempty)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro ψ hψ
      have hex := (Finset.mem_filter.1 hψ).2
      simp only [pick, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).2
    · intro ψ₁ h₁ ψ₂ h₂ heq
      by_contra hne
      have hex₁ := (Finset.mem_filter.1 h₁).2
      have hex₂ := (Finset.mem_filter.1 h₂).2
      simp only [pick, hex₁, hex₂, ↓reduceDIte] at heq
      exact hCpw (Finset.mem_filter.1 h₁).1 (Finset.mem_filter.1 h₂).1 hne _ _
        (Classical.choose_spec hex₁).1 (Classical.choose_spec hex₂).1 heq
  have hne : (C \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hsub_bad : bad ⊆ C := Finset.filter_subset _ C
    have := Finset.card_sdiff_add_card_eq_card hsub_bad
    rw [hem, Finset.card_empty, zero_add] at this
    omega
  obtain ⟨ψ, hψ⟩ := hne
  obtain ⟨hψC, hψnb⟩ := Finset.mem_sdiff.1 hψ
  obtain ⟨hψF, hψy⟩ := Finset.mem_filter.1 (hCsub hψC)
  refine ⟨ψ, hψF, hψy, fun u hu huW => hψnb (Finset.mem_filter.2 ⟨hψC, u, hu, huW⟩)⟩

/-- One-vertex extension avoiding `W` using robustness property 2. -/
lemma IsRobust.exists_ext_avoid {H : Host} {T : BipTree} {η : ℕ} {F : Finset (T.V → H.V)}
    (hR : IsRobust H T η F) {S : Finset T.V} {w : T.V}
    (hS : T.IsSubtree S) (hSw : T.IsSubtree (insert w S)) (hw : w ∉ S)
    {φ : T.V → H.V} (hφ : φ ∈ F) {W : Finset H.V} (hW : W.card < η) :
    ∃ ψ ∈ F, (∀ v ∈ S, ψ v = φ v) ∧ ψ w ∉ W := by
  let extF := F.filter fun ψ => restrictMap S ψ = restrictMap S φ
  have hp : T.IsExtPair (S, insert w S) :=
    ⟨hS, hSw, Finset.subset_insert w S, Finset.card_insert_of_notMem hw⟩
  have hcard := hR.2.2 S (insert w S) hp φ hφ
  let vals := extF.image fun ψ => ψ w
  have hvals : (restrictFam (insert w S) extF).card ≤ vals.card := by
    refine Finset.card_le_card_of_injOn (fun g => g ⟨w, Finset.mem_insert_self w S⟩) ?_ ?_
    · intro g hg
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hg
      exact Finset.mem_image_of_mem _ hψ
    · intro g₁ hg₁ g₂ hg₂ heq
      obtain ⟨ψ₁, hψ₁, rfl⟩ := Finset.mem_image.1 hg₁
      obtain ⟨ψ₂, hψ₂, rfl⟩ := Finset.mem_image.1 hg₂
      funext x
      rcases Finset.mem_insert.1 x.2 with hxw | hxS
      · simpa [restrictMap, hxw] using heq
      · have h1 := congrFun (Finset.mem_filter.1 hψ₁).2 ⟨x.1, hxS⟩
        have h2 := congrFun (Finset.mem_filter.1 hψ₂).2 ⟨x.1, hxS⟩
        exact h1.trans h2.symm
  have hdiff : (vals \ W).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
    have := Finset.card_le_card hem
    change η ≤ (restrictFam (insert w S) extF).card at hcard
    omega
  obtain ⟨y, hy⟩ := hdiff
  obtain ⟨hyV, hyW⟩ := Finset.mem_sdiff.1 hy
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hyV
  obtain ⟨hψF, hψS⟩ := Finset.mem_filter.1 hψ
  exact ⟨ψ, hψF, fun v hv => congrFun hψS ⟨v, hv⟩, hyW⟩

/-- Greedy multi-vertex subtree extension avoiding `W` (when `S ⊆ S'` and `S ≠ S' → |W| < η`). -/
theorem IsRobust.exists_extend_subtree_avoid {H : Host} {T : BipTree} {η : ℕ}
    {F : Finset (T.V → H.V)} (hR : IsRobust H T η F) {S S' : Finset T.V}
    (hS : T.IsSubtree S) (hS' : T.IsSubtree S') (hsub : S ⊆ S')
    {φ : T.V → H.V} (hφ : φ ∈ F) {W : Finset H.V} (hW : S ≠ S' → W.card < η) :
    ∃ ψ ∈ F, (∀ v ∈ S, ψ v = φ v) ∧ ∀ v ∈ S' \ S, ψ v ∉ W := by
  suffices ∀ d (S' : Finset T.V), T.IsSubtree S' → S ⊆ S' → S'.card - S.card = d →
      (S ≠ S' → W.card < η) → ∃ ψ ∈ F, (∀ v ∈ S, ψ v = φ v) ∧ ∀ v ∈ S' \ S, ψ v ∉ W from
    this _ S' hS' hsub rfl hW
  intro d
  induction d with
  | zero =>
    intro S' _ hsub hd _
    have heq : S = S' := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst heq; exact ⟨φ, hφ, fun _ _ => rfl, by simp⟩
  | succ d ih =>
    intro S' hS' hsub hd hW
    have hne : S ≠ S' := fun h => by subst h; omega
    obtain ⟨w, hw_sd, hleaf⟩ := T.exists_leaf_mem_sdiff hS hS' hsub hne
    obtain ⟨hwS', hwS⟩ := Finset.mem_sdiff.1 hw_sd
    let S₁ := S'.erase w
    have hS₁ : T.IsSubtree S₁ := T.isSubtree_erase_leaf hS' hwS' hleaf
    have hsub₁ : S ⊆ S₁ := fun x hx => Finset.mem_erase.2 ⟨fun h => hwS (h ▸ hx), hsub hx⟩
    have hd₁ : S₁.card - S.card = d := by
      rw [Finset.card_erase_of_mem hwS']; have := Finset.card_le_card hsub; omega
    obtain ⟨ψ₁, hψ₁F, hψ₁S, hψ₁W⟩ := ih S₁ hS₁ hsub₁ hd₁ (fun _ => hW hne)
    have hins : insert w S₁ = S' := Finset.insert_erase hwS'
    obtain ⟨ψ, hψF, hψS₁, hψw⟩ := hR.exists_ext_avoid hS₁ (hins ▸ hS') (Finset.notMem_erase w S')
      hψ₁F (hW hne)
    refine ⟨ψ, hψF, fun v hv => (hψS₁ v (hsub₁ hv)).trans (hψ₁S v hv), fun v hv => ?_⟩
    obtain ⟨hvS', hvS⟩ := Finset.mem_sdiff.1 hv
    by_cases hvw : v = w
    · exact hvw ▸ hψw
    · rw [hψS₁ v (Finset.mem_erase.2 ⟨hvw, hvS'⟩)]
      exact hψ₁W v (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hvw, hvS'⟩, hvS⟩)

/-- Single two-edge step moving a leaf `u` away from `W`. -/
lemma IsRobust.move_leaf_step {H : Host} {T : BipTree} {η : ℕ} {F : Finset (T.V → H.V)}
    (hR : IsRobust H T η F) (hT : 2 ≤ T.edges) {u : T.V} (hu : T.IsLeaf u)
    {φ : T.V → H.V} (hφ : φ ∈ F) {W : Finset H.V} (hW : (insert (φ u) W).card < η) :
    ∃ (φ' : T.V → H.V) (z : H.V), φ' ∈ F ∧
      (∀ u', T.IsLeaf u' → u' ≠ u → φ' u' = φ u') ∧
      z ∉ W ∧ φ' u ∉ W ∧ z ≠ φ u ∧ φ' u ≠ φ u ∧ φ' u ≠ z ∧
      H.graph.Adj (φ u) z ∧ H.graph.Adj z (φ' u) := by
  obtain ⟨ψ, hψF, hψlv, hψint⟩ := hR.exists_avoid_interior hφ hW
  have hψu : ψ u = φ u := congrFun hψlv ⟨u, hu⟩
  obtain ⟨zT, huz, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hu
  have hz_nl : ¬ T.IsLeaf zT := T.neighbor_not_isLeaf hT hu huz
  have hz_out := hψint zT hz_nl
  have hzW : ψ zT ∉ W := fun h => hz_out (Finset.mem_insert_of_mem h)
  have hzφu : ψ zT ≠ φ u := fun h => hz_out (h ▸ Finset.mem_insert_self _ _)
  let S := Finset.univ.erase u
  have hS : T.IsSubtree S := T.isSubtree_erase_leaf T.isSubtree_univ (Finset.mem_univ u) (by
    rw [BipTree.IsLeaf, T.degree_sub_eq_card_filter]
    have : (Finset.univ.filter fun y => T.graph.Adj u y) = T.graph.neighborFinset u := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    exact hu)
  have hins : insert u S = Finset.univ := Finset.insert_erase (Finset.mem_univ u)
  obtain ⟨φ', hφ'F, hφ'S, hφ'out⟩ := hR.exists_ext_avoid hS (hins ▸ T.isSubtree_univ)
    (Finset.notMem_erase u _) hψF hW
  have hφ'W : φ' u ∉ W := fun h => hφ'out (Finset.mem_insert_of_mem h)
  have hφ'φu : φ' u ≠ φ u := fun h => hφ'out (h ▸ Finset.mem_insert_self _ _)
  have hφ'z : φ' zT = ψ zT := hφ'S zT (Finset.mem_erase.2 ⟨huz.ne.symm, Finset.mem_univ _⟩)
  refine ⟨φ', ψ zT, hφ'F, fun u' hu' hne => ?_, hzW, hφ'W, hzφu, hφ'φu, ?_, ?_, ?_⟩
  · exact (hφ'S u' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)).trans (congrFun hψlv ⟨u', hu'⟩)
  · intro heq; exact huz.ne ((hR.1 φ' hφ'F).2 (heq.trans hφ'z.symm))
  · rw [← hψu]; exact (hR.1 ψ hψF).1.2 u zT huz
  · rw [← hφ'z]; exact (hR.1 φ' hφ'F).1.2 zT u huz.symm

/-- Moving a leaf (`even.tex` Section 2.3): for any `t ≥ 0` with `|W| + 2t + 1 ≤ η`, move leaf `u`
along a fresh simple `2t`-edge path avoiding `W` (on all indices `≥ 1`) while keeping all other
leaf images fixed. -/
theorem IsRobust.move_leaf {H : Host} {T : BipTree} {η : ℕ} {F : Finset (T.V → H.V)}
    (hR : IsRobust H T η F) (hT : 2 ≤ T.edges) {u : T.V} (hu : T.IsLeaf u) :
    ∀ (t : ℕ) {φ : T.V → H.V}, φ ∈ F → ∀ (W : Finset H.V), W.card + 2 * t + 1 ≤ η →
      ∃ (φ' : T.V → H.V) (P : Fin (2 * t + 1) → H.V),
        φ' ∈ F ∧
        (t = 0 → φ' = φ) ∧
        (∀ u', T.IsLeaf u' → u' ≠ u → φ' u' = φ u') ∧
        IsSimplePath H.graph (2 * t) (φ u) (φ' u) P ∧
        (∀ i : Fin (2 * t + 1), 0 < i.val → P i ∉ W) := by
  intro t
  induction t with
  | zero =>
    intro φ hφ _ _
    exact ⟨φ, fun _ => φ u, hφ, fun _ => rfl, fun _ _ _ => rfl,
      ⟨fun a b _ => Fin.ext (by omega), rfl, rfl, fun i => Fin.elim0 i⟩,
      fun i hi => by omega⟩
  | succ t ih =>
    intro φ hφ W hW
    have hW1 : (insert (φ u) W).card < η :=
      lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
    obtain ⟨φ₁, z, hφ₁F, hφ₁lv, hzW, hφ₁W, hzφ, hφ₁φ, hφ₁z, hadj1, hadj2⟩ :=
      hR.move_leaf_step hT hu hφ hW1
    let W₂ := insert (φ u) (insert z W)
    have hW2 : W₂.card + 2 * t + 1 ≤ η := by
      have c1 := Finset.card_insert_le (φ u) (insert z W)
      have c2 := Finset.card_insert_le z W
      dsimp only [W₂]; omega
    obtain ⟨φ', P', hφ'F, _, hφ'lv, ⟨hP'inj, hP'0, hP'last, hP'adj⟩, hP'W⟩ := ih hφ₁F W₂ hW2
    let P : Fin (2 * (t + 1) + 1) → H.V := fun i =>
      if h0 : i.val = 0 then φ u
      else if h1 : i.val = 1 then z
      else P' ⟨i.val - 2, by omega⟩
    have hP_ge2 : ∀ i : Fin (2 * (t + 1) + 1), 2 ≤ i.val → P i ≠ φ u ∧ P i ≠ z ∧ P i ∉ W := by
      intro i hi
      have h0 : i.val ≠ 0 := by omega
      have h1 : i.val ≠ 1 := by omega
      simp only [P, h0, h1, ↓reduceDIte]
      by_cases hi2 : i.val = 2
      · have : (⟨i.val - 2, by omega⟩ : Fin (2 * t + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [this, hP'0]; exact ⟨hφ₁φ, hφ₁z, hφ₁W⟩
      · have hm := hP'W ⟨i.val - 2, by omega⟩ (by dsimp; omega)
        exact ⟨fun h => hm (h ▸ Finset.mem_insert_self _ _),
          fun h => hm (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _)),
          fun h => hm (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
    refine ⟨φ', P, hφ'F, fun h => by omega,
      fun u' hu' hne => (hφ'lv u' hu' hne).trans (hφ₁lv u' hu' hne),
      ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · by_cases hb1 : b.val = 1
        · simp only [P, ha0, hb1, ↓reduceDIte] at hab; exact (hzφ hab.symm).elim
        · have := (hP_ge2 b (by omega)).1; simp only [P, ha0, ↓reduceDIte] at hab; exact (this hab.symm).elim
      · by_cases ha1 : a.val = 1
        · simp only [P, ha1, hb0, ↓reduceDIte] at hab; exact (hzφ hab).elim
        · have := (hP_ge2 a (by omega)).1; simp only [P, hb0, ↓reduceDIte] at hab; exact (this hab).elim
      · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
        · exact Fin.ext (by omega)
        · have := (hP_ge2 b (by omega)).2.1; simp only [P, ha1, ↓reduceDIte] at hab; exact (this hab.symm).elim
        · have := (hP_ge2 a (by omega)).2.1; simp only [P, hb1, ↓reduceDIte] at hab; exact (this hab).elim
        · simp only [P, ha0, ha1, hb0, hb1, ↓reduceDIte] at hab
          have := congrArg Fin.val (hP'inj hab)
          dsimp at this
          exact Fin.ext (by omega)
    · simp [P]
    · simp only [P, Fin.val_last, show 2 * (t + 1) ≠ 0 by omega, show 2 * (t + 1) ≠ 1 by omega,
        ↓reduceDIte]
      have : (⟨2 * (t + 1) - 2, by omega⟩ : Fin (2 * t + 1)) = Fin.last (2 * t) :=
        Fin.ext (by dsimp; omega)
      rwa [this]
    · intro i
      by_cases hi0 : i.val = 0
      · simp only [P, Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte]; exact hadj1
      · by_cases hi1 : i.val = 1
        · simp only [P, Fin.val_castSucc, Fin.val_succ, hi1, show 1 ≠ 0 by omega,
            show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega, ↓reduceDIte]
          have : (⟨1 + 1 - 2, by omega⟩ : Fin (2 * t + 1)) = 0 := Fin.ext rfl
          rwa [this, hP'0]
        · simp only [P, Fin.val_castSucc, Fin.val_succ, hi0, hi1,
            show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega, ↓reduceDIte]
          have h := hP'adj ⟨i.val - 2, by omega⟩
          have e1 : (⟨i.val - 2, by omega⟩ : Fin (2 * t)).castSucc = ⟨i.val - 2, by omega⟩ := rfl
          have e2 : (⟨i.val - 2, by omega⟩ : Fin (2 * t)).succ = ⟨i.val + 1 - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [e1, e2] at h
    · intro i hi
      by_cases hi1 : i.val = 1
      · simp only [P, hi1, ↓reduceDIte]; exact hzW
      · exact (hP_ge2 i (by omega)).2.2

/-! ## Section 10: Concrete path and spider trees, and linkage helpers -/

/-- The `j`-edge path tree on `Fin (j + 1)` starting on side `s₀`. -/
def pathGraph' (j : ℕ) : SimpleGraph (Fin (j + 1)) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance (j : ℕ) : DecidableRel (pathGraph' j).Adj :=
  fun a b => inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

lemma pathGraph'_isTree (j : ℕ) : (pathGraph' j).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (pathGraph' j).Connected := by
    have hr : ∀ (m : ℕ) (hm : m < j + 1), (pathGraph' j).Reachable 0 ⟨m, hm⟩ := by
      intro m; induction m with
      | zero => intro _; exact .refl _
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (G := pathGraph' j) (Or.inl rfl))
    exact ⟨fun a b => (hr a.val a.isLt).symm.trans (hr b.val b.isLt)⟩
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  congr 1
  have hbij : (Finset.univ : Finset (Fin j)).card = (pathGraph' j).edgeFinset.card :=
    Finset.card_bij (fun (i : Fin j) _ => s(i.castSucc, i.succ))
      (fun i _ => SimpleGraph.mem_edgeFinset.2
        (show (pathGraph' j).Adj i.castSucc i.succ from Or.inl rfl))
      (fun i₁ _ i₂ _ h => by
        rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (congrArg (fun x : Fin (j + 1) => x.val) h1)
        · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
      (fun e he => by
        induction e using Sym2.ind with
        | _ a b =>
          rcases (show (pathGraph' j).Adj a b from SimpleGraph.mem_edgeFinset.1 he) with h | h
          · exact ⟨⟨a.val, by omega⟩, Finset.mem_univ _,
              congrArg₂ (fun x y => s(x, y)) (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
          · exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, by
              rw [Sym2.eq_swap]
              exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (by dsimp; omega)) (Fin.ext rfl)⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- The `j`-edge path tree on `Fin (j + 1)` with vertex `0` on side `s₀`. -/
abbrev pathTree (j : ℕ) (s₀ : Bool) : BipTree where
  V := Fin (j + 1)
  graph := pathGraph' j
  isTree := pathGraph'_isTree j
  side a := if a.val % 2 = 0 then s₀ else !s₀
  bip a b h := by
    have h' : a.val + 1 = b.val ∨ b.val + 1 = a.val := h
    cases s₀ <;> split_ifs <;> simp_all <;> omega

lemma pathTree_edges (j : ℕ) (s₀ : Bool) : (pathTree j s₀).edges = j := by
  simp [BipTree.edges, Fintype.card_fin]

lemma pathTree_degree (j : ℕ) (s₀ : Bool) (u : Fin (j + 1)) :
    (pathTree j s₀).graph.degree u =
      (if 0 < u.val then 1 else 0) + (if u.val < j then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let L : Finset (Fin (j + 1)) := if h : 0 < u.val then {⟨u.val - 1, by omega⟩} else ∅
  let R : Finset (Fin (j + 1)) := if h : u.val < j then {⟨u.val + 1, by omega⟩} else ∅
  have heq : (pathTree j s₀).graph.neighborFinset u = L ∪ R := by
    ext v
    rw [SimpleGraph.mem_neighborFinset (pathTree j s₀).graph u v, Finset.mem_union]
    change (u.val + 1 = v.val ∨ v.val + 1 = u.val) ↔ v ∈ L ∨ v ∈ R
    constructor
    · rintro (h | h)
      · right; dsimp [R]; split_ifs
        · exact Finset.mem_singleton.2 (Fin.ext (by dsimp; omega))
        · omega
      · left; dsimp [L]; split_ifs
        · exact Finset.mem_singleton.2 (Fin.ext (by dsimp; omega))
        · omega
    · rintro (h | h)
      · dsimp [L] at h; split_ifs at h with hu
        · right; have := congrArg Fin.val (Finset.mem_singleton.1 h); dsimp at this; omega
        · exact (Finset.notMem_empty v h).elim
      · dsimp [R] at h; split_ifs at h with hu
        · left; have := congrArg Fin.val (Finset.mem_singleton.1 h); dsimp at this; omega
        · exact (Finset.notMem_empty v h).elim
  have hdisj : Disjoint L R := Finset.disjoint_left.2 fun v h1 h2 => by
    dsimp [L, R] at h1 h2
    split_ifs at h1 <;> split_ifs at h2 <;> try exact Finset.notMem_empty v ‹_›
    have e1 := congrArg Fin.val (Finset.mem_singleton.1 h1)
    have e2 := congrArg Fin.val (Finset.mem_singleton.1 h2)
    dsimp at e1 e2; omega
  rw [heq, Finset.card_union_of_disjoint hdisj]
  dsimp [L, R]; split_ifs <;> simp

lemma pathTree_isLeaf_iff {j : ℕ} (hj : 1 ≤ j) (s₀ : Bool) (u : (pathTree j s₀).V) :
    (pathTree j s₀).IsLeaf u ↔ u.val = 0 ∨ u.val = j := by
  have hd := pathTree_degree j s₀ u
  have hlt : u.val < j + 1 := u.isLt
  rw [BipTree.IsLeaf, hd]
  split_ifs <;> omega

lemma pathTree_isSubtree_Icc (j : ℕ) (s₀ : Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ j) :
    (pathTree j s₀).IsSubtree
      (Finset.univ.filter fun x : (pathTree j s₀).V => a ≤ x.val ∧ x.val ≤ b) := by
  let S := Finset.univ.filter fun x : Fin (j + 1) => a ≤ x.val ∧ x.val ≤ b
  have haS : (⟨a, by omega⟩ : Fin (j + 1)) ∈ S := by simp [S, hab]
  have hr : ∀ (d : ℕ) (hd : a + d ≤ b),
      ((pathGraph' j).induce (S : Set _)).Reachable ⟨⟨a, by omega⟩, haS⟩
        ⟨⟨a + d, by omega⟩, by simp [S, hd]⟩ := by
    intro d; induction d with
    | zero => intro _; exact .refl _
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact Or.inl (by dsimp; omega)
  have : Nonempty (S : Set (Fin (j + 1))) := ⟨⟨⟨a, by omega⟩, haS⟩⟩
  refine ⟨fun x y => ?_⟩
  have hx := (Finset.mem_filter.1 x.2).2
  have hy := (Finset.mem_filter.1 y.2).2
  have rx := hr (x.1.val - a) (by omega)
  have ry := hr (y.1.val - a) (by omega)
  have hxe : (⟨⟨a + (x.1.val - a), by omega⟩, by simp [S]; omega⟩ : S) = x :=
    Subtype.ext (Fin.ext (by dsimp; omega))
  have hye : (⟨⟨a + (y.1.val - a), by omega⟩, by simp [S]; omega⟩ : S) = y :=
    Subtype.ext (Fin.ext (by dsimp; omega))
  exact (hxe ▸ rx).symm.trans (hye ▸ ry)

lemma pathTree_countSide_even (k : ℕ) (s₀ : Bool) :
    (pathTree (2 * k) s₀).countSide s₀ = k + 1 ∧
    (pathTree (2 * k) s₀).countSide (!s₀) = k := by
  have hev : (Finset.univ.filter fun a : Fin (2 * k + 1) => a.val % 2 = 0).card = k + 1 := by
    rw [show k + 1 = (Finset.univ : Finset (Fin (k + 1))).card by simp]
    refine (Finset.card_bij (fun (i : Fin (k + 1)) _ => (⟨2 * i.val, by omega⟩ : Fin (2 * k + 1)))
      ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro a ha; have := (Finset.mem_filter.1 ha).2
      exact ⟨⟨a.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hc1 : (pathTree (2 * k) s₀).countSide s₀ = k + 1 := by
    rw [← hev]; dsimp [BipTree.countSide, pathTree]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases s₀ <;> split_ifs <;> simp_all
  have hsum := (pathTree (2 * k) s₀).countSide_add
  have hcard : Fintype.card (pathTree (2 * k) s₀).V = 2 * k + 1 := Fintype.card_fin _
  rw [hcard] at hsum
  refine ⟨hc1, ?_⟩
  cases s₀ <;> simp only [Bool.not_false, Bool.not_true] at hc1 hsum ⊢ <;> omega

lemma treeNorm_pathTree_even (H : Host) (k : ℕ) :
    treeNorm H (pathTree (2 * k) false) = H.edgeCount * H.a ^ ((k : ℤ) - 1) * H.b ^ (k : ℤ) := by
  obtain ⟨hM, hN⟩ := pathTree_countSide_even k false
  simp only [Bool.not_false] at hN
  rw [treeNorm, hM, hN]
  push_cast
  ring_nf

/-- Reversing a `j`-edge path tree gives a side-preserving tree isomorphism. -/
def pathTree_rev (j : ℕ) (s₀ : Bool) :
    (pathTree j s₀).Iso (pathTree j (if j % 2 = 0 then s₀ else !s₀)) where
  toIso := {
    toEquiv := Fin.revPerm
    map_rel_iff' := fun {a b} => by
      change (a.rev.val + 1 = b.rev.val ∨ b.rev.val + 1 = a.rev.val) ↔
        (a.val + 1 = b.val ∨ b.val + 1 = a.val)
      rw [Fin.val_rev, Fin.val_rev]
      omega
  }
  map_side u := by
    change (if u.rev.val % 2 = 0 then (if j % 2 = 0 then s₀ else !s₀)
      else !(if j % 2 = 0 then s₀ else !s₀)) = if u.val % 2 = 0 then s₀ else !s₀
    rw [Fin.val_rev]
    cases s₀ <;> split_ifs <;> simp_all <;> omega

/-- The `s`-legged spider graph with leg lengths `len : Fin s → ℕ`. -/
def spiderGraph (s : ℕ) (len : Fin s → ℕ) : SimpleGraph (Unit ⊕ Σ i : Fin s, Fin (len i)) where
  Adj x y :=
    match x, y with
    | .inl _, .inr p | .inr p, .inl _ => p.2.val = 0
    | .inr p, .inr q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
    | .inl _, .inl _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl _ => exact h
    | inr p => rcases h with ⟨_, h | h⟩ <;> omega⟩

instance (s : ℕ) (len : Fin s → ℕ) : DecidableRel (spiderGraph s len).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [spiderGraph] <;> infer_instance

lemma spiderGraph_isTree (s : ℕ) (len : Fin s → ℕ) : (spiderGraph s len).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (spiderGraph s len).Connected := by
    have hr : ∀ (i : Fin s) (m : ℕ) (hm : m < len i),
        (spiderGraph s len).Reachable (.inl ()) (.inr ⟨i, ⟨m, hm⟩⟩) := by
      intro i m; induction m with
      | zero => intro hm; exact SimpleGraph.Adj.reachable (G := spiderGraph s len) rfl
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable (G := spiderGraph s len) ⟨rfl, Or.inl rfl⟩)
    have hr' : ∀ x : Unit ⊕ Σ i : Fin s, Fin (len i),
        (spiderGraph s len).Reachable (.inl ()) x := by
      rintro (⟨⟩ | ⟨i, ⟨m, hm⟩⟩)
      · exact .refl _
      · exact hr i m hm
    exact ⟨fun a b => (hr' a).symm.trans (hr' b)⟩
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_unit, add_comm 1]
  congr 1
  rw [← Finset.card_univ]
  let mkE : (Σ i : Fin s, Fin (len i)) → Sym2 (Unit ⊕ Σ i : Fin s, Fin (len i)) := fun p =>
    if h : p.2.val = 0 then s(.inl (), .inr p)
    else s(.inr ⟨p.1, ⟨p.2.val - 1, by omega⟩⟩, .inr p)
  refine (Finset.card_bij (fun p _ => mkE p) ?_ ?_ ?_).symm
  · rintro ⟨i, ⟨m, hm⟩⟩ _
    dsimp [mkE]
    split_ifs with h0
    · exact SimpleGraph.mem_edgeFinset.2
        (show (spiderGraph s len).Adj (.inl ()) (.inr ⟨i, ⟨m, hm⟩⟩) from h0)
    · exact SimpleGraph.mem_edgeFinset.2
        (show (spiderGraph s len).Adj (.inr ⟨i, ⟨m - 1, by omega⟩⟩) (.inr ⟨i, ⟨m, hm⟩⟩) from
          ⟨rfl, Or.inl (by dsimp; omega)⟩)
  · rintro ⟨i₁, ⟨m₁, hm₁⟩⟩ _ ⟨i₂, ⟨m₂, hm₂⟩⟩ _ heq
    dsimp [mkE] at heq
    split_ifs at heq with h1 h2 h2
    · rcases Sym2.eq_iff.1 heq with ⟨_, hb⟩ | ⟨ha, hb⟩
      · exact Sum.inr.inj hb
      · cases ha
    · rcases Sym2.eq_iff.1 heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    · rcases Sym2.eq_iff.1 heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · cases ha
      · cases hb
    · rcases Sym2.eq_iff.1 heq with ⟨_, hb⟩ | ⟨ha, hb⟩
      · exact Sum.inr.inj hb
      · exfalso
        have e1 := congrArg (fun p : Σ i, Fin (len i) => p.2.val) (Sum.inr.inj ha)
        have e2 := congrArg (fun p : Σ i, Fin (len i) => p.2.val) (Sum.inr.inj hb)
        dsimp at e1 e2; omega
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : (spiderGraph s len).Adj x y := SimpleGraph.mem_edgeFinset.1 he
      cases x with
      | inl u =>
        cases u; cases y with
        | inl _ => exact hxy.elim
        | inr p => exact ⟨p, Finset.mem_univ _, by simp [mkE, show p.2.val = 0 from hxy]⟩
      | inr p =>
        cases y with
        | inl u =>
          cases u; exact ⟨p, Finset.mem_univ _, by
            rw [Sym2.eq_swap]; simp [mkE, show p.2.val = 0 from hxy]⟩
        | inr q =>
          rcases p with ⟨i, ⟨a, ha⟩⟩; rcases q with ⟨j, ⟨b, hb⟩⟩
          rcases hxy with ⟨hij, h | h⟩
          · dsimp at hij h; subst hij
            refine ⟨⟨i, ⟨b, hb⟩⟩, Finset.mem_univ _, ?_⟩
            dsimp [mkE]; split_ifs with h0
            · omega
            · congr 2; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          · dsimp at hij h; subst hij
            refine ⟨⟨i, ⟨a, ha⟩⟩, Finset.mem_univ _, ?_⟩
            rw [Sym2.eq_swap]
            dsimp [mkE]; split_ifs with h0
            · omega
            · congr 2; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))

/-- The `s`-legged spider tree with leg lengths `len` and center on side `s₀`. -/
abbrev spiderTree (s : ℕ) (len : Fin s → ℕ) (s₀ : Bool) : BipTree where
  V := Unit ⊕ Σ i : Fin s, Fin (len i)
  graph := spiderGraph s len
  isTree := spiderGraph_isTree s len
  side x := match x with
    | .inl _ => s₀
    | .inr p => if p.2.val % 2 = 1 then s₀ else !s₀
  bip x y h := by
    cases x with
    | inl _ =>
      cases y with
      | inl _ => exact h.elim
      | inr p =>
        have h0 : p.2.val = 0 := h
        simp [h0]
    | inr p =>
      cases y with
      | inl _ =>
        have h0 : p.2.val = 0 := h
        simp [h0]
      | inr q =>
        have h' : p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := h
        change (if p.2.val % 2 = 1 then s₀ else !s₀) ≠ if q.2.val % 2 = 1 then s₀ else !s₀
        rcases h'.2 with hd | hd <;> cases s₀ <;> split_ifs <;> simp_all <;> omega

lemma spiderTree_edges (s : ℕ) (len : Fin s → ℕ) (s₀ : Bool) :
    (spiderTree s len s₀).edges = ∑ i : Fin s, len i := by
  simp [BipTree.edges, Fintype.card_sigma, Fintype.card_fin]

lemma spiderTree_degree_center {s : ℕ} {len : Fin s → ℕ} (hlen : ∀ i, 1 ≤ len i) (s₀ : Bool) :
    (spiderTree s len s₀).graph.degree (.inl ()) = s := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : (Finset.univ : Finset (Fin s)).card =
      ((spiderTree s len s₀).graph.neighborFinset (.inl ())).card :=
    Finset.card_bij (fun (i : Fin s) _ => Sum.inr ⟨i, ⟨0, hlen i⟩⟩)
      (fun i _ => (SimpleGraph.mem_neighborFinset _ _ _).2 rfl)
      (fun _ _ _ _ h => congrArg Sigma.fst (Sum.inr.inj h))
      (fun x hx => by
        have hadj : (spiderGraph s len).Adj (.inl ()) x := (SimpleGraph.mem_neighborFinset _ _ _).1 hx
        cases x with
        | inl _ => exact hadj.elim
        | inr p =>
          refine ⟨p.1, Finset.mem_univ _, ?_⟩
          congr 1; rcases p with ⟨i, ⟨m, hm⟩⟩; have hm0 : m = 0 := hadj; subst hm0; rfl)
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

lemma spiderTree_isLeaf_iff {s : ℕ} (hs : 2 ≤ s) {len : Fin s → ℕ} (hlen : ∀ i, 1 ≤ len i)
    (s₀ : Bool) (u : (spiderTree s len s₀).V) :
    (spiderTree s len s₀).IsLeaf u ↔
      ∃ i : Fin s, u = .inr ⟨i, ⟨len i - 1, Nat.sub_lt (hlen i) Nat.one_pos⟩⟩ := by
  cases u with
  | inl x =>
    cases x
    rw [BipTree.IsLeaf, spiderTree_degree_center hlen s₀]
    constructor
    · intro h; omega
    · rintro ⟨_, h⟩; cases h
  | inr p =>
    rcases p with ⟨i, ⟨m, hm⟩⟩
    have hd : (spiderTree s len s₀).graph.degree (.inr ⟨i, ⟨m, hm⟩⟩) =
        1 + if m + 1 < len i then 1 else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let prev : Unit ⊕ Σ i : Fin s, Fin (len i) :=
        if h0 : m = 0 then .inl () else .inr ⟨i, ⟨m - 1, by omega⟩⟩
      let nxt : Finset (Unit ⊕ Σ i : Fin s, Fin (len i)) :=
        if hlt : m + 1 < len i then {.inr ⟨i, ⟨m + 1, hlt⟩⟩} else ∅
      have heq : (spiderTree s len s₀).graph.neighborFinset (.inr ⟨i, ⟨m, hm⟩⟩) =
          insert prev nxt := by
        ext v
        rw [SimpleGraph.mem_neighborFinset (spiderTree s len s₀).graph _ v, Finset.mem_insert]
        cases v with
        | inl x =>
          cases x
          change m = 0 ↔ Sum.inl () = prev ∨ Sum.inl () ∈ nxt
          dsimp [prev, nxt]
          split_ifs with h0 hlt hlt <;> simp [h0]
        | inr q =>
          rcases q with ⟨j, ⟨r, hr⟩⟩
          change (i = j ∧ (m + 1 = r ∨ r + 1 = m)) ↔
            Sum.inr ⟨j, ⟨r, hr⟩⟩ = prev ∨ Sum.inr ⟨j, ⟨r, hr⟩⟩ ∈ nxt
          constructor
          · rintro ⟨hij, h | h⟩
            · subst hij
              right; dsimp [nxt]; split_ifs
              · simp only [Finset.mem_singleton, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
                exact Fin.ext (by dsimp; omega)
              · omega
            · subst hij
              left; dsimp [prev]; split_ifs
              · omega
              · simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
                exact Fin.ext (by dsimp; omega)
          · rintro (hp | hn)
            · dsimp [prev] at hp
              split_ifs at hp with h0
              cases hp; exact ⟨rfl, Or.inr (by omega)⟩
            · dsimp [nxt] at hn
              split_ifs at hn with hlt
              · obtain ⟨hij, hr'⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj (Finset.mem_singleton.1 hn))
                subst hij; have := congrArg Fin.val (eq_of_heq hr'); dsimp at this
                exact ⟨rfl, Or.inl (by omega)⟩
              · exact (Finset.notMem_empty _ hn).elim
      have hnot : prev ∉ nxt := by
        dsimp [prev, nxt]
        split_ifs <;> simp only [Finset.notMem_empty, not_false_eq_true, Finset.mem_singleton,
          Sum.inl_ne_inr, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [heq, Finset.card_insert_of_notMem hnot, add_comm]
      dsimp [nxt]; split_ifs <;> simp
    rw [BipTree.IsLeaf, hd]
    constructor
    · intro h
      have hnm : ¬ m + 1 < len i := by split_ifs at h with hlt <;> omega
      refine ⟨i, ?_⟩
      congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    · rintro ⟨j, hj⟩
      obtain ⟨hij, hm'⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj hj)
      subst hij
      have := congrArg Fin.val (eq_of_heq hm'); dsimp at this
      split_ifs <;> omega

lemma spiderTree_countSide_even (Q k : ℕ) (s₀ : Bool) :
    (spiderTree Q (fun _ => 2 * k) s₀).countSide s₀ = k * Q + 1 ∧
    (spiderTree Q (fun _ => 2 * k) s₀).countSide (!s₀) = k * Q := by
  have hN : (spiderTree Q (fun _ => 2 * k) s₀).countSide (!s₀) = k * Q := by
    rw [BipTree.countSide]
    rw [show k * Q = (Finset.univ : Finset (Fin Q × Fin k)).card by simp [mul_comm]]
    refine (Finset.card_bij
      (fun (p : Fin Q × Fin k) _ =>
        Sum.inr ⟨p.1, ⟨2 * p.2.val, Nat.mul_lt_mul_of_pos_left p.2.isLt Nat.two_pos⟩⟩)
      ?_ ?_ ?_).symm
    · rintro ⟨i, r⟩ _
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change (if (2 * r.val) % 2 = 1 then s₀ else !s₀) = !s₀
      rw [ite_eq_right_iff]; intro h; omega
    · rintro ⟨i₁, ⟨r₁, hr₁⟩⟩ _ ⟨i₂, ⟨r₂, hr₂⟩⟩ _ h
      obtain ⟨hi, hr⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj h)
      subst hi
      have := congrArg Fin.val (eq_of_heq hr); dsimp at this
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · rintro (⟨⟩ | ⟨i, ⟨m, hm⟩⟩) hx
      · have hs : s₀ = !s₀ := (Finset.mem_filter.1 hx).2
        cases s₀ <;> simp at hs
      · have hs : (if m % 2 = 1 then s₀ else !s₀) = !s₀ := (Finset.mem_filter.1 hx).2
        have hodd : m % 2 = 0 := by cases s₀ <;> split_ifs at hs <;> simp at hs <;> omega
        have hm' : m < 2 * k := hm
        refine ⟨(i, ⟨m / 2, by omega⟩), Finset.mem_univ _, ?_⟩
        congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
  have hsum := (spiderTree Q (fun _ => 2 * k) s₀).countSide_add
  have hcard : Fintype.card (spiderTree Q (fun _ => 2 * k) s₀).V = 2 * (k * Q) + 1 := by
    change Fintype.card (Unit ⊕ Σ _ : Fin Q, Fin (2 * k)) = _
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    simp [Fintype.card_fin]; ring
  rw [hcard] at hsum
  refine ⟨?_, hN⟩
  cases s₀ <;> simp only [Bool.not_false, Bool.not_true] at hN hsum ⊢ <;> omega

lemma treeNorm_spiderTree_even (H : Host) (Q k : ℕ) :
    treeNorm H (spiderTree Q (fun _ => 2 * k) false) =
      H.edgeCount * H.a ^ ((k * Q : ℤ) - 1) * H.b ^ (k * Q : ℤ) := by
  obtain ⟨hM, hN⟩ := spiderTree_countSide_even Q k false
  simp only [Bool.not_false] at hN
  rw [treeNorm, hM, hN]
  push_cast
  ring_nf

/-- Reversing a simple `L`-edge path. -/
lemma IsSimplePath.rev {V : Type} {G : SimpleGraph V} {L : ℕ} {u v : V}
    {p : Fin (L + 1) → V} (hp : IsSimplePath G L u v p) :
    IsSimplePath G L v u (p ∘ Fin.rev) := by
  refine ⟨hp.1.comp Fin.rev_injective, ?_, ?_, fun i => ?_⟩
  · simpa using hp.2.2.1
  · simpa using hp.2.1
  · have h := (hp.2.2.2 i.rev).symm
    have e1 : i.rev.succ = i.castSucc.rev :=
      Fin.ext (by rw [Fin.val_succ, Fin.val_rev, Fin.val_rev, Fin.val_castSucc]; omega)
    have e2 : i.rev.castSucc = i.succ.rev :=
      Fin.ext (by rw [Fin.val_castSucc, Fin.val_rev, Fin.val_rev, Fin.val_succ]; omega)
    rwa [e1, e2] at h

lemma IsLinked.symm {V : Type} {G : SimpleGraph V} {L h : ℕ} {u v : V}
    (huv : IsLinked G L h u v) : IsLinked G L h v u := by
  obtain ⟨hne, P, hP, hdisj⟩ := huv
  refine ⟨hne.symm, fun r => P r ∘ Fin.rev, fun r => (hP r).rev,
    fun r₁ r₂ hr i j hi1 hi2 hj1 hj2 => ?_⟩
  exact hdisj r₁ r₂ hr i.rev j.rev
    (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)
    (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)

lemma IsLinked.irrefl {V : Type} {G : SimpleGraph V} {L h : ℕ} (u : V) :
    ¬ IsLinked G L h u u := fun h => h.1 rfl

/-- The auxiliary link graph `R` on `V` joining `(L, h)`-linked vertices. -/
def linkedGraph {V : Type} (G : SimpleGraph V) (L h : ℕ) : SimpleGraph V where
  Adj := IsLinked G L h
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => IsLinked.irrefl u⟩

end EvenSubdiv
