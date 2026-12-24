import EvenSubdiv.Defs
import EvenSubdiv.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stretching robust paths, retained path families, and Theorem 1

Implements Sections 3 and 4 of `certxiv:2612.00174`:
1. Path concatenation and Lemma 5 (`lem_stretch`).
2. Recursive retained and heavy path families, admissibility, reversal symmetry,
   robust subfamily extraction, and subpath projection bounds.
3. Greedy embedding of `F^{(2k)}` from a linked copy of a multigraph `F`.
4. Theorem 1 (`theorem_multi`), giving `ex(m, n, F^{(L)}) = O(m^{1/2 + 1/L} √n + n)`
   for every loopless multigraph `F` with at least one edge and every even `L ≥ 2`.
-/

namespace EvenSubdiv

open scoped BigOperators

/-! ## Section 1: Path concatenation and Lemma 5 -/

/-- Concatenate a map on `Fin (L₁ + 1)` with a map on `Fin (L₂ + 1)` sharing their join vertex. -/
def concatPath {V : Type*} {L₁ L₂ : ℕ} (p : Fin (L₁ + 1) → V) (q : Fin (L₂ + 1) → V) :
    Fin (L₁ + L₂ + 1) → V :=
  fun i => if h : i.val ≤ L₁ then p ⟨i.val, by omega⟩ else q ⟨i.val - L₁, by omega⟩

/-- Transport a simple path across an equality of lengths. -/
lemma IsSimplePath.cast {V : Type} {G : SimpleGraph V} {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    {u v : V} {p : Fin (L₁ + 1) → V} (hp : IsSimplePath G L₁ u v p) :
    IsSimplePath G L₂ u v (fun i => p ⟨i.val, by omega⟩) := by
  subst hL
  simpa using hp

/-- Concatenate two simple paths sharing only their joining endpoint `w`. -/
lemma IsSimplePath.append {V : Type} {G : SimpleGraph V} {L₁ L₂ : ℕ} {u w v : V}
    {p : Fin (L₁ + 1) → V} {q : Fin (L₂ + 1) → V}
    (hp : IsSimplePath G L₁ u w p) (hq : IsSimplePath G L₂ w v q)
    (hdisj : ∀ (i : Fin (L₁ + 1)) (j : Fin (L₂ + 1)), i.val < L₁ → 0 < j.val → p i ≠ q j) :
    IsSimplePath G (L₁ + L₂) u v (concatPath p q) := by
  rcases hp with ⟨hpinj, hp0, hplast, hpadj⟩
  rcases hq with ⟨hqinj, hq0, hqlast, hqadj⟩
  have hjoin : p ⟨L₁, by omega⟩ = q ⟨0, by omega⟩ := hplast.trans hq0.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    dsimp [concatPath] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have := congrArg Fin.val (hpinj heq); exact Fin.ext this
    · by_cases hi₁ : i₁.val = L₁
      · have h1 : p ⟨i₁.val, by omega⟩ = q ⟨0, by omega⟩ := by
          rw [show (⟨i₁.val, by omega⟩ : Fin (L₁ + 1)) = ⟨L₁, by omega⟩ from Fin.ext hi₁, hjoin]
        have := congrArg Fin.val (hqinj (h1.symm.trans heq)); dsimp at this; omega
      · exact (hdisj ⟨i₁.val, by omega⟩ ⟨i₂.val - L₁, by omega⟩ (by dsimp; omega) (by dsimp; omega) heq).elim
    · by_cases hi₂ : i₂.val = L₁
      · have h2 : p ⟨i₂.val, by omega⟩ = q ⟨0, by omega⟩ := by
          rw [show (⟨i₂.val, by omega⟩ : Fin (L₁ + 1)) = ⟨L₁, by omega⟩ from Fin.ext hi₂, hjoin]
        have := congrArg Fin.val (hqinj (heq.trans h2)); dsimp at this; omega
      · exact (hdisj ⟨i₂.val, by omega⟩ ⟨i₁.val - L₁, by omega⟩ (by dsimp; omega) (by dsimp; omega) heq.symm).elim
    · have := congrArg Fin.val (hqinj heq); dsimp at this; exact Fin.ext (by omega)
  · simp [concatPath, hp0]
  · dsimp [concatPath, Fin.last]
    split_ifs with h
    · have hL₂ : L₂ = 0 := by omega
      subst hL₂
      simpa [Fin.last] using hjoin.trans hqlast
    · convert hqlast using 2; ext; dsimp [Fin.last]; omega
  · intro i
    dsimp [concatPath]
    split_ifs with h₁ h₂ h₂
    · exact hpadj ⟨i.val, by omega⟩
    · have hi : i.val = L₁ := by omega
      have h1 : p ⟨i.val, by omega⟩ = q ⟨0, by omega⟩ := by
        rw [show (⟨i.val, by omega⟩ : Fin (L₁ + 1)) = ⟨L₁, by omega⟩ from Fin.ext hi, hjoin]
      have h2 : q ⟨i.val + 1 - L₁, by omega⟩ = q ⟨1, by omega⟩ := by
        congr 1; ext; dsimp; omega
      rw [h1, h2]
      exact hqadj ⟨0, by omega⟩
    · omega
    · have h2 : (⟨i.val + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) =
          (⟨i.val - L₁, by omega⟩ : Fin L₂).succ := Fin.ext (by dsimp; omega)
      rw [h2]
      exact hqadj ⟨i.val - L₁, by omega⟩

/-- Single-path version of Lemma 5: stretch an even segment of length `2l` inside a copy
from an `η`-robust family of `j`-edge paths to a simple `2k`-edge path whose interior avoids `W`. -/
lemma lem_stretch_single {H : Host} {k j l η : ℕ} {s₀ : Bool}
    {F : Finset (Fin (j + 1) → H.V)} (hR : IsRobust H (pathTree j s₀) η F)
    (hj2 : 2 ≤ j) (_hjk : j ≤ 2 * k) (hl1 : 1 ≤ l) (hjkl : j ≤ k + l) (hlj : 2 * l ≤ j)
    {φ : Fin (j + 1) → H.V} (hφ : φ ∈ F)
    {a : ℕ} (ha : a + 2 * l ≤ j) {W : Finset H.V} (hW : W.card + 2 * k + 1 ≤ η) :
    ∃ P : Fin (2 * k + 1) → H.V,
      IsSimplePath H.graph (2 * k) (φ ⟨a, by omega⟩) (φ ⟨a + 2 * l, by omega⟩) P ∧
      ∀ i : Fin (2 * k + 1), 0 < i.val → i.val < 2 * k → P i ∉ W := by
  let T := pathTree j s₀
  have hj1 : 1 ≤ j := by omega
  have hT2 : 2 ≤ T.edges := by simpa [T, pathTree_edges] using hj2
  let b := a + 2 * l
  let S : Finset (Fin (j + 1)) := Finset.univ.filter fun x => a ≤ x.val ∧ x.val ≤ b
  have hS : T.IsSubtree S := pathTree_isSubtree_Icc j s₀ (by omega) ha
  obtain ⟨ψ₁, hψ₁F, hψ₁S, hψ₁W⟩ :=
    hR.exists_extend_subtree_avoid hS T.isSubtree_univ (Finset.subset_univ S) hφ (W := W)
      (fun _ => by omega)
  have hψ₁copy : IsCopy H T ψ₁ := hR.1 ψ₁ hψ₁F
  have hψ₁inj : Function.Injective ψ₁ := hψ₁copy.2
  have hψ₁a : ψ₁ ⟨a, by omega⟩ = φ ⟨a, by omega⟩ := hψ₁S _ (by simp [S, b])
  have hψ₁b : ψ₁ ⟨b, by omega⟩ = φ ⟨b, by omega⟩ := hψ₁S _ (by simp [S, b])
  have hψ₁_out : ∀ r : Fin (j + 1), r.val < a ∨ b < r.val → ψ₁ r ∉ W := by
    intro r hr
    apply hψ₁W r
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter]
    omega
  let outer : Finset (Fin (j + 1)) := Finset.univ.filter fun r => r.val ≤ a ∨ b ≤ r.val
  have houter_card : outer.card ≤ j - 2 * l + 2 := by
    let O₁ : Finset (Fin (j + 1)) := Finset.univ.filter fun r => r.val ≤ a
    let O₂ : Finset (Fin (j + 1)) := Finset.univ.filter fun r => b ≤ r.val
    have hsub : outer ⊆ O₁ ∪ O₂ := by
      intro r hr; simp only [outer, O₁, O₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr ⊢; exact hr
    have hO₁ : O₁.card ≤ a + 1 := by
      have hsub' : O₁ ⊆ (Finset.univ : Finset (Fin (a + 1))).image
          (fun i => ⟨i.val, by omega⟩) := by
        intro r hr
        have hra : r.val ≤ a := (Finset.mem_filter.1 hr).2
        exact Finset.mem_image.2 ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by simp))
    have hO₂ : O₂.card ≤ j - b + 1 := by
      have hsub' : O₂ ⊆ (Finset.univ : Finset (Fin (j - b + 1))).image
          (fun i => ⟨b + i.val, by omega⟩) := by
        intro r hr
        have hrb : b ≤ r.val := (Finset.mem_filter.1 hr).2
        exact Finset.mem_image.2 ⟨⟨r.val - b, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      exact (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by simp))
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le O₁ O₂)
    omega
  let W₁ : Finset H.V := W ∪ outer.image ψ₁
  have hW₁_card : W₁.card ≤ W.card + (j - 2 * l + 2) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans houter_card) _)
  let t : ℕ := k + l - j
  have h0leaf : T.IsLeaf (0 : Fin (j + 1)) := (pathTree_isLeaf_iff hj1 s₀ 0).2 (Or.inl rfl)
  have hjleaf : T.IsLeaf (Fin.last j) := (pathTree_isLeaf_iff hj1 s₀ (Fin.last j)).2 (Or.inr rfl)
  obtain ⟨ψ₂, p₂, hψ₂F, _, hψ₂leaves, hp₂, hp₂W₁⟩ :=
    hR.move_leaf hT2 h0leaf t hψ₁F W₁ (by omega)
  have hψ₂last : ψ₂ (Fin.last j) = ψ₁ (Fin.last j) :=
    hψ₂leaves (Fin.last j) hjleaf (by intro heq; have := congrArg Fin.val heq; dsimp [Fin.last] at this; omega)
  let P₂pos : Finset H.V := (Finset.univ : Finset (Fin (2 * t))).image (fun i => p₂ i.succ)
  let W₂ : Finset H.V := W₁ ∪ P₂pos
  have hW₂_lt : W₂.card < η := by
    have hP₂ : P₂pos.card ≤ 2 * t := Finset.card_image_le.trans (by simp)
    have hU : W₂.card ≤ W₁.card + (2 * t) :=
      (Finset.card_union_le W₁ P₂pos).trans (Nat.add_le_add_left hP₂ _)
    omega
  obtain ⟨ψ₃, hψ₃F, hψ₃leaves, hψ₃W₂⟩ := hR.exists_avoid_interior hψ₂F hW₂_lt
  have hψ₃copy : IsCopy H T ψ₃ := hR.1 ψ₃ hψ₃F
  have hψ₃0 : ψ₃ 0 = ψ₂ 0 := congrFun hψ₃leaves ⟨0, h0leaf⟩
  have hψ₃last : ψ₃ (Fin.last j) = ψ₁ (Fin.last j) :=
    (congrFun hψ₃leaves ⟨Fin.last j, hjleaf⟩).trans hψ₂last
  let p₁ : Fin (a + 1) → H.V := fun i => ψ₁ ⟨a - i.val, by omega⟩
  have hp₁ : IsSimplePath H.graph a (ψ₁ ⟨a, by omega⟩) (ψ₁ 0) p₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ heq
      have := congrArg Fin.val (hψ₁inj heq); dsimp at this; exact Fin.ext (by omega)
    · simp [p₁]
    · simp [p₁]
    · intro i; exact hψ₁copy.1.2 _ _ (Or.inr (by dsimp; omega))
  have hp₃ : IsSimplePath H.graph j (ψ₂ 0) (ψ₁ (Fin.last j)) ψ₃ := by
    refine ⟨hψ₃copy.2, hψ₃0, hψ₃last, ?_⟩
    intro i; exact hψ₃copy.1.2 _ _ (Or.inl rfl)
  let p₄ : Fin (j - b + 1) → H.V := fun i => ψ₁ ⟨j - i.val, by omega⟩
  have hp₄ : IsSimplePath H.graph (j - b) (ψ₁ (Fin.last j)) (ψ₁ ⟨b, by omega⟩) p₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ heq
      have := congrArg Fin.val (hψ₁inj heq); dsimp at this; exact Fin.ext (by omega)
    · simp [p₄, Fin.last]
    · simp only [p₄]; congr 1; ext; dsimp [Fin.last]; omega
    · intro i; exact hψ₁copy.1.2 _ _ (Or.inr (by dsimp; omega))
  have hp₁_W₁ : ∀ i : Fin (a + 1), p₁ i ∈ W₁ := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.2
      ⟨⟨a - i.val, by omega⟩, by simp [outer], rfl⟩)
  have hp₄_W₁ : ∀ i : Fin (j - b + 1), p₄ i ∈ W₁ := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.2
      ⟨⟨j - i.val, by omega⟩, by simp [outer]; omega, rfl⟩)
  have hp₂_W₂ : ∀ i : Fin (2 * t + 1), p₂ i ∈ W₂ := by
    intro i
    by_cases hi : i.val = 0
    · have : p₂ i = ψ₁ 0 := by rw [show i = 0 from Fin.ext hi, hp₂.2.1]
      rw [this]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨0, by simp [outer], rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, by congr 1; ext; dsimp; omega⟩)
  have hp₃_int : ∀ i : Fin (j + 1), 0 < i.val → i.val < j → ψ₃ i ∉ W₂ := by
    intro i hi0 hij
    apply hψ₃W₂ i
    rw [pathTree_isLeaf_iff hj1 s₀ i]; omega
  let p₁₂ := concatPath p₁ p₂
  have hp₁₂ : IsSimplePath H.graph (a + 2 * t) (ψ₁ ⟨a, by omega⟩) (ψ₂ 0) p₁₂ := by
    refine hp₁.append hp₂ fun i₁ i₂ _ hi₂ heq => ?_
    exact hp₂W₁ i₂ hi₂ (heq ▸ hp₁_W₁ i₁)
  let p₁₂₃ := concatPath p₁₂ ψ₃
  have hp₁₂₃ : IsSimplePath H.graph (a + 2 * t + j) (ψ₁ ⟨a, by omega⟩) (ψ₁ (Fin.last j)) p₁₂₃ := by
    refine hp₁₂.append hp₃ fun i₁₂ i₃ _ hi₃ heq => ?_
    by_cases hij : i₃.val < j
    · apply hp₃_int i₃ hi₃ hij
      rw [← heq]
      dsimp [p₁₂, concatPath]
      split_ifs
      · exact Finset.mem_union_left _ (hp₁_W₁ _)
      · exact hp₂_W₂ _
    · have h3 : ψ₃ i₃ = ψ₁ (Fin.last j) := by
        rw [show i₃ = Fin.last j from Fin.ext (by dsimp [Fin.last]; omega), hψ₃last]
      rw [h3] at heq
      dsimp [p₁₂, concatPath] at heq
      split_ifs at heq with hle
      · have := congrArg Fin.val (hψ₁inj heq); dsimp [Fin.last] at this; omega
      · have hlast_W₁ : ψ₁ (Fin.last j) ∈ W₁ := hp₄.2.1 ▸ hp₄_W₁ 0
        exact hp₂W₁ ⟨i₁₂.val - a, by omega⟩ (by dsimp; omega) (heq.symm ▸ hlast_W₁)
  let p₁₂₃₄ := concatPath p₁₂₃ p₄
  have hp₁₂₃₄ : IsSimplePath H.graph (a + 2 * t + j + (j - b))
      (ψ₁ ⟨a, by omega⟩) (ψ₁ ⟨b, by omega⟩) p₁₂₃₄ := by
    refine hp₁₂₃.append hp₄ fun i₁₂₃ i₄ hi₁₂₃ hi₄ heq => ?_
    dsimp [p₁₂₃, p₁₂, concatPath] at heq
    split_ifs at heq with h1 h2
    · have := congrArg Fin.val (hψ₁inj heq); dsimp at this; omega
    · exact hp₂W₁ ⟨i₁₂₃.val - a, by omega⟩ (by dsimp; omega) (heq ▸ hp₄_W₁ i₄)
    · exact hp₃_int ⟨i₁₂₃.val - (a + 2 * t), by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (heq ▸ Finset.mem_union_left _ (hp₄_W₁ i₄))
  have hlen : a + 2 * t + j + (j - b) = 2 * k := by omega
  refine ⟨fun i => p₁₂₃₄ ⟨i.val, by omega⟩, ?_, ?_⟩
  · rw [← hψ₁a, ← hψ₁b]
    exact hp₁₂₃₄.cast hlen
  · intro i hi0 hik
    dsimp [p₁₂₃₄, p₁₂₃, p₁₂, concatPath]
    split_ifs with h1 h2
    · exact hψ₁_out ⟨a - i.val, by omega⟩ (Or.inl (by dsimp; omega))
    · exact fun hm => hp₂W₁ ⟨i.val - a, by omega⟩ (by dsimp; omega) (Finset.mem_union_left _ hm)
    · by_cases hlt : i.val < a + 2 * t + j
      · exact fun hm => hp₃_int ⟨i.val - (a + 2 * t), by omega⟩ (by dsimp; omega)
          (by dsimp; omega) (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      · have heq : ψ₃ ⟨i.val - (a + 2 * t), by omega⟩ = ψ₁ (Fin.last j) := by
          rw [show (⟨i.val - (a + 2 * t), by omega⟩ : Fin (j + 1)) = Fin.last j from
            Fin.ext (by dsimp [Fin.last]; omega), hψ₃last]
        rw [heq]
        exact hψ₁_out (Fin.last j) (Or.inr (by dsimp [Fin.last]; omega))
    · exact hψ₁_out ⟨j - (i.val - (a + 2 * t + j)), by omega⟩ (Or.inr (by dsimp; omega))

/-- **Lemma 5** (`lem:stretch`): in an `η`-robust family of `j`-edge paths, the endpoints of
any segment of even length `2l` (with `2 ≤ j ≤ 2k`, `max(1, j - k) ≤ l ≤ j / 2`) are
`(2k, h)`-linked whenever `h * (2k) + 2k + 1 ≤ η`. -/
theorem lem_stretch {H : Host} {k j l h η : ℕ} {s₀ : Bool}
    {F : Finset (Fin (j + 1) → H.V)} (hR : IsRobust H (pathTree j s₀) η F)
    (hj2 : 2 ≤ j) (hjk : j ≤ 2 * k) (hl1 : 1 ≤ l) (hjkl : j ≤ k + l) (hlj : 2 * l ≤ j)
    {φ : Fin (j + 1) → H.V} (hφ : φ ∈ F)
    {a : ℕ} (ha : a + 2 * l ≤ j) (hη : h * (2 * k) + 2 * k + 1 ≤ η) :
    IsLinked H.graph (2 * k) h (φ ⟨a, by omega⟩) (φ ⟨a + 2 * l, by omega⟩) := by
  let u := φ ⟨a, by omega⟩
  let v := φ ⟨a + 2 * l, by omega⟩
  have huv : u ≠ v := by
    intro heq
    have := congrArg Fin.val ((hR.1 φ hφ).2 heq); dsimp at this; omega
  refine ⟨huv, ?_⟩
  suffices ∀ r ≤ h, ∃ P : Fin r → Fin (2 * k + 1) → H.V,
      (∀ q, IsSimplePath H.graph (2 * k) u v (P q)) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ → ∀ i₁ i₂ : Fin (2 * k + 1),
        0 < i₁.val → i₁.val < 2 * k → 0 < i₂.val → i₂.val < 2 * k → P q₁ i₁ ≠ P q₂ i₂ from
    this h le_rfl
  intro r
  induction r with
  | zero => intro _; exact ⟨Fin.elim0, fun q => q.elim0, fun q => q.elim0⟩
  | succ r ih =>
    intro hr
    obtain ⟨P, hP, hPdisj⟩ := ih (by omega)
    let intIdx : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter fun i => 0 < i.val ∧ i.val < 2 * k
    have hint_card : intIdx.card ≤ 2 * k := by
      have hsub : intIdx ⊆ (Finset.univ : Finset (Fin (2 * k))).image Fin.castSucc := by
        intro i hi
        have := (Finset.mem_filter.1 hi).2
        exact Finset.mem_image.2 ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    let W : Finset H.V := Finset.univ.biUnion fun q : Fin r => intIdx.image (P q)
    have hW_card : W.card ≤ r * (2 * k) := by
      calc W.card ≤ ∑ q : Fin r, (intIdx.image (P q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q : Fin r, (2 * k) := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hint_card
        _ = r * (2 * k) := by simp
    have hrk : r * (2 * k) ≤ h * (2 * k) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨p, hp, hpW⟩ := lem_stretch_single hR hj2 hjk hl1 hjkl hlj hφ ha (W := W) (by omega)
    have hp_mem : ∀ q : Fin r, ∀ i₁ i₂ : Fin (2 * k + 1),
        0 < i₁.val → i₁.val < 2 * k → 0 < i₂.val → i₂.val < 2 * k → P q i₁ ≠ p i₂ := by
      intro q i₁ i₂ h10 h1k h20 h2k heq
      apply hpW i₂ h20 h2k
      rw [← heq]
      exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_image.2
        ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h10, h1k⟩, rfl⟩⟩
    refine ⟨Fin.snoc P p, ?_, ?_⟩
    · intro q
      refine Fin.lastCases ?_ ?_ q
      · rw [Fin.snoc_last]; exact hp
      · intro q'; rw [Fin.snoc_castSucc]; exact hP q'
    · intro q₁ q₂
      refine Fin.lastCases ?_ ?_ q₁
      · refine Fin.lastCases (fun hne => (hne rfl).elim)
          (fun q₂' _ i₁ i₂ h10 h1k h20 h2k => by
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (hp_mem q₂' i₂ i₁ h20 h2k h10 h1k).symm) q₂
      · intro q₁'
        refine Fin.lastCases
          (fun _ i₁ i₂ h10 h1k h20 h2k => by
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hp_mem q₁' i₁ i₂ h10 h1k h20 h2k)
          (fun q₂' hne i₁ i₂ h10 h1k h20 h2k => by
            simp only [Fin.snoc_castSucc]
            exact hPdisj q₁' q₂' (fun h => hne (congrArg Fin.castSucc h)) i₁ i₂ h10 h1k h20 h2k) q₂

/-! ## Section 2: Recursive retained and heavy path families -/

/-- Side of vertex `a` on a path starting at side `s₀`, matching `(pathTree j s₀).side`. -/
def pathSide (s₀ : Bool) (a : ℕ) : Bool :=
  if a % 2 = 0 then s₀ else !s₀

@[simp] lemma pathSide_zero (s₀ : Bool) : pathSide s₀ 0 = s₀ := by
  simp [pathSide]

lemma pathSide_add (s₀ : Bool) (a b : ℕ) : pathSide (pathSide s₀ a) b = pathSide s₀ (a + b) := by
  dsimp [pathSide]; cases s₀ <;> split_ifs <;> simp_all <;> omega

lemma pathSide_sub (s₀ : Bool) {a b : ℕ} (h : b ≤ a) :
    pathSide s₀ (a - b) = pathSide (pathSide s₀ a) b := by
  rw [pathSide_add]
  dsimp [pathSide]; cases s₀ <;> split_ifs <;> simp_all <;> omega

lemma pathSide_self (s₀ : Bool) (a : ℕ) : pathSide (pathSide s₀ a) a = s₀ := by
  rw [pathSide_add, pathSide, show (a + a) % 2 = 0 by omega]; simp

/-- Extract the length-`j'` subpath starting at offset `a` from a length-`j` path map. -/
def subpathMap (j j' a : ℕ) (ha : a + j' ≤ j) {α : Type*} (φ : Fin (j + 1) → α) :
    Fin (j' + 1) → α :=
  fun i => φ ⟨a + i.val, by omega⟩

lemma subpathMap_self (j : ℕ) (ha : 0 + j ≤ j) {α : Type*} (φ : Fin (j + 1) → α) :
    subpathMap j j 0 ha φ = φ := by
  funext i; simp [subpathMap]

lemma subpathMap_subpathMap {j j₁ j₂ a₁ a₂ : ℕ} (h₁ : a₁ + j₁ ≤ j) (h₂ : a₂ + j₂ ≤ j₁)
    {α : Type*} (φ : Fin (j + 1) → α) :
    subpathMap j₁ j₂ a₂ h₂ (subpathMap j j₁ a₁ h₁ φ) =
      subpathMap j j₂ (a₁ + a₂) (by omega) φ := by
  funext i; simp [subpathMap, Nat.add_assoc]

/-- The vertex interval `[a, b]` inside `Fin (j + 1)`. -/
def pathIcc (j a b : ℕ) : Finset (Fin (j + 1)) :=
  Finset.univ.filter fun x : Fin (j + 1) => a ≤ x.val ∧ x.val ≤ b

/-- Isomorphism between `pathTree j' (pathSide s₀ a)` and the induced interval `[a, a + j']`. -/
def pathSubtreeIso (j j' a : ℕ) (ha : a + j' ≤ j) (s₀ : Bool) :
    (pathTree j' (pathSide s₀ a)).Iso
      ((pathTree j s₀).sub (pathIcc j a (a + j')) (pathTree_isSubtree_Icc j s₀ (by omega) ha)) where
  toIso := {
    toFun := fun i => ⟨⟨a + i.val, by omega⟩, by simp [pathIcc]; omega⟩
    invFun := fun x => ⟨x.1.val - a, by have := (Finset.mem_filter.1 x.2).2; omega⟩
    left_inv := fun i => Fin.ext (by dsimp; omega)
    right_inv := fun x => Subtype.ext (Fin.ext (by
      have := (Finset.mem_filter.1 x.2).2; dsimp; omega))
    map_rel_iff' := fun {x y} => by
      change (a + x.val + 1 = a + y.val ∨ a + y.val + 1 = a + x.val) ↔
        (x.val + 1 = y.val ∨ y.val + 1 = x.val)
      omega
  }
  map_side := fun i => by
    change pathSide s₀ (a + i.val) = pathSide (pathSide s₀ a) i.val
    exact (pathSide_add s₀ a i.val).symm

/-- Compose two `BipTree` isomorphisms. -/
def BipTree.Iso.trans {T₁ T₂ T₃ : BipTree} (e₁ : T₁.Iso T₂) (e₂ : T₂.Iso T₃) : T₁.Iso T₃ where
  toIso := e₁.toIso.trans e₂.toIso
  map_side u := (e₂.map_side (e₁.toIso u)).trans (e₁.map_side u)

/-- Induced subtree isomorphism along an equality of vertex subsets. -/
def BipTree.subIsoOfEq {T : BipTree} {S₁ S₂ : Finset T.V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) (heq : S₁ = S₂) :
    (T.sub S₁ h₁).Iso (T.sub S₂ h₂) where
  toIso := {
    toFun := fun x => ⟨x.1, heq ▸ x.2⟩
    invFun := fun x => ⟨x.1, heq.symm ▸ x.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_rel_iff' := Iff.rfl
  }
  map_side _ := rfl

lemma IsSideHom.subpath {H : Host} {j j' a : ℕ} (ha : a + j' ≤ j) {s₀ : Bool}
    {φ : Fin (j + 1) → H.V} (hφ : IsSideHom H (pathTree j s₀) φ) :
    IsSideHom H (pathTree j' (pathSide s₀ a)) (subpathMap j j' a ha φ) := by
  refine ⟨fun i => ?_, fun x y hxy => ?_⟩
  · have h := hφ.1 ⟨a + i.val, by omega⟩
    change H.side (φ ⟨a + i.val, by omega⟩) = pathSide s₀ (a + i.val) at h
    change H.side (φ ⟨a + i.val, by omega⟩) = pathSide (pathSide s₀ a) i.val
    rwa [pathSide_add]
  · apply hφ.2 ⟨a + x.val, by omega⟩ ⟨a + y.val, by omega⟩
    change a + x.val + 1 = a + y.val ∨ a + y.val + 1 = a + x.val
    have : x.val + 1 = y.val ∨ y.val + 1 = x.val := hxy
    omega

lemma IsCopy.subpath {H : Host} {j j' a : ℕ} (ha : a + j' ≤ j) {s₀ : Bool}
    {φ : Fin (j + 1) → H.V} (hφ : IsCopy H (pathTree j s₀) φ) :
    IsCopy H (pathTree j' (pathSide s₀ a)) (subpathMap j j' a ha φ) := by
  refine ⟨hφ.1.subpath ha, fun x y heq => ?_⟩
  have := congrArg Fin.val (hφ.2 heq); dsimp at this; exact Fin.ext (by omega)

/-- Recursively defined family of retained `j`-edge path copies starting at side `s₀`. -/
noncomputable def retainedPaths (H : Host) (η : ℕ) :
    (j : ℕ) → Bool → Finset (Fin (j + 1) → H.V)
  | 0, _ => ∅
  | 1, s₀ => by
    classical
    exact (sideHomFinset H (pathTree 1 s₀)).filter Function.Injective
  | j + 2, s₀ => by
    classical
    let cand := (sideHomFinset H (pathTree (j + 2) s₀)).filter fun φ =>
      Function.Injective φ ∧
        ∀ (j' : Fin (j + 2)) (a : ℕ) (ha : a + j'.val ≤ j + 2), 1 ≤ j'.val →
          subpathMap (j + 2) j'.val a ha φ ∈ retainedPaths H η j'.val (pathSide s₀ a)
    exact cand.filter fun φ =>
      ¬ IsHeavy H (pathTree (j + 2) s₀) η cand ((pathTree (j + 2) s₀).leafVec φ)
termination_by j => j

/-- Candidate `j`-edge path copies all of whose proper subpaths (of length `≥ 1`) are retained. -/
noncomputable def candPaths (H : Host) (η j : ℕ) (s₀ : Bool) : Finset (Fin (j + 1) → H.V) := by
  classical
  exact (sideHomFinset H (pathTree j s₀)).filter fun φ =>
    Function.Injective φ ∧
      ∀ (j' a : ℕ), 1 ≤ j' → j' < j → ∀ (ha : a + j' ≤ j),
        subpathMap j j' a ha φ ∈ retainedPaths H η j' (pathSide s₀ a)

/-- Heavy candidate `j`-edge path copies removed at stage `j` (`mathcal B_j`). -/
noncomputable def badPaths (H : Host) (η j : ℕ) (s₀ : Bool) : Finset (Fin (j + 1) → H.V) := by
  classical
  exact (candPaths H η j s₀).filter fun φ =>
    IsHeavy H (pathTree j s₀) η (candPaths H η j s₀) ((pathTree j s₀).leafVec φ)

lemma retainedPaths_zero (H : Host) (η : ℕ) (s₀ : Bool) :
    retainedPaths H η 0 s₀ = ∅ := by
  rw [retainedPaths]

lemma mem_retainedPaths_one {H : Host} {η : ℕ} {s₀ : Bool} {φ : Fin 2 → H.V} :
    φ ∈ retainedPaths H η 1 s₀ ↔ IsCopy H (pathTree 1 s₀) φ := by
  classical
  rw [retainedPaths]
  simp [sideHomFinset, IsCopy]

lemma mem_candPaths {H : Host} {η j : ℕ} {s₀ : Bool} {φ : Fin (j + 1) → H.V} :
    φ ∈ candPaths H η j s₀ ↔
      IsCopy H (pathTree j s₀) φ ∧
        ∀ (j' a : ℕ), 1 ≤ j' → j' < j → ∀ (ha : a + j' ≤ j),
          subpathMap j j' a ha φ ∈ retainedPaths H η j' (pathSide s₀ a) := by
  classical
  simp [candPaths, sideHomFinset, IsCopy, and_assoc]

lemma mem_badPaths {H : Host} {η j : ℕ} {s₀ : Bool} {φ : Fin (j + 1) → H.V} :
    φ ∈ badPaths H η j s₀ ↔
      φ ∈ candPaths H η j s₀ ∧
        IsHeavy H (pathTree j s₀) η (candPaths H η j s₀) ((pathTree j s₀).leafVec φ) := by
  classical
  simp [badPaths]

lemma mem_retainedPaths_of_two_le {H : Host} {η j : ℕ} (hj : 2 ≤ j) {s₀ : Bool}
    {φ : Fin (j + 1) → H.V} :
    φ ∈ retainedPaths H η j s₀ ↔
      φ ∈ candPaths H η j s₀ ∧
        ¬ IsHeavy H (pathTree j s₀) η (candPaths H η j s₀) ((pathTree j s₀).leafVec φ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  classical
  rw [retainedPaths]
  have hcand : (sideHomFinset H (pathTree (m + 2) s₀)).filter (fun ψ =>
      Function.Injective ψ ∧
        ∀ (j' : Fin (m + 2)) (a : ℕ) (ha : a + j'.val ≤ m + 2), 1 ≤ j'.val →
          subpathMap (m + 2) j'.val a ha ψ ∈ retainedPaths H η j'.val (pathSide s₀ a)) =
      candPaths H η (m + 2) s₀ := by
    ext ψ
    rw [Finset.mem_filter, mem_sideHomFinset, mem_candPaths, IsCopy, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun j' a hj'1 hj'lt ha => h3 ⟨j', hj'lt⟩ a ha hj'1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun j' a ha hj'1 => h3 j'.val a hj'1 j'.isLt ha⟩
  have hcand_any : ∀ [DecidablePred fun ψ : Fin (m + 2 + 1) → H.V =>
      Function.Injective ψ ∧
        ∀ (j' : Fin (m + 2)) (a : ℕ) (ha : a + j'.val ≤ m + 2), 1 ≤ j'.val →
          subpathMap (m + 2) j'.val a ha ψ ∈ retainedPaths H η j'.val (pathSide s₀ a)],
      (sideHomFinset H (pathTree (m + 2) s₀)).filter (fun ψ =>
        Function.Injective ψ ∧
          ∀ (j' : Fin (m + 2)) (a : ℕ) (ha : a + j'.val ≤ m + 2), 1 ≤ j'.val →
            subpathMap (m + 2) j'.val a ha ψ ∈ retainedPaths H η j'.val (pathSide s₀ a)) =
        candPaths H η (m + 2) s₀ := fun {_} => by convert hcand
  rw [Finset.mem_filter, hcand_any]

lemma retainedPaths_subset_cand {H : Host} {η j : ℕ} (hj : 1 ≤ j) (s₀ : Bool) :
    retainedPaths H η j s₀ ⊆ candPaths H η j s₀ := by
  intro φ hφ
  by_cases hj2 : 2 ≤ j
  · exact ((mem_retainedPaths_of_two_le hj2).1 hφ).1
  · have hj1 : j = 1 := by omega
    subst hj1
    exact mem_candPaths.2 ⟨mem_retainedPaths_one.1 hφ, fun _ _ h1 h2 => by omega⟩

lemma badPaths_subset_cand (H : Host) (η j : ℕ) (s₀ : Bool) :
    badPaths H η j s₀ ⊆ candPaths H η j s₀ :=
  fun _ hφ => (mem_badPaths.1 hφ).1

lemma retainedPaths_subset_copy {H : Host} {η j : ℕ} {s₀ : Bool}
    {φ : Fin (j + 1) → H.V} (hφ : φ ∈ retainedPaths H η j s₀) :
    IsCopy H (pathTree j s₀) φ := by
  cases j with
  | zero => rw [retainedPaths_zero] at hφ; exact (Finset.notMem_empty _ hφ).elim
  | succ m => exact (mem_candPaths.1 (retainedPaths_subset_cand (by omega) s₀ hφ)).1

lemma badPaths_subset_copy {H : Host} {η j : ℕ} {s₀ : Bool}
    {φ : Fin (j + 1) → H.V} (hφ : φ ∈ badPaths H η j s₀) :
    IsCopy H (pathTree j s₀) φ :=
  (mem_candPaths.1 (badPaths_subset_cand H η j s₀ hφ)).1

lemma candPaths_eq_union (H : Host) (η : ℕ) {j : ℕ} (hj : 2 ≤ j) (s₀ : Bool) :
    candPaths H η j s₀ = retainedPaths H η j s₀ ∪ badPaths H η j s₀ := by
  ext φ
  rw [Finset.mem_union, mem_retainedPaths_of_two_le hj, mem_badPaths]
  tauto

lemma retainedPaths_disjoint_badPaths (H : Host) (η : ℕ) {j : ℕ} (hj : 2 ≤ j) (s₀ : Bool) :
    Disjoint (retainedPaths H η j s₀) (badPaths H η j s₀) := by
  rw [Finset.disjoint_left]
  intro φ h₁ h₂
  exact ((mem_retainedPaths_of_two_le hj).1 h₁).2 (mem_badPaths.1 h₂).2

lemma retainedPaths_inter_badPaths (H : Host) (η : ℕ) {j : ℕ} (hj : 2 ≤ j) (s₀ : Bool) :
    retainedPaths H η j s₀ ∩ badPaths H η j s₀ = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (retainedPaths_disjoint_badPaths H η hj s₀)

lemma retainedPaths_subpath {H : Host} {η j j' a : ℕ} {s₀ : Bool}
    (hj' : 1 ≤ j') (ha : a + j' ≤ j) {φ : Fin (j + 1) → H.V}
    (hφ : φ ∈ retainedPaths H η j s₀) :
    subpathMap j j' a ha φ ∈ retainedPaths H η j' (pathSide s₀ a) := by
  by_cases hlt : j' < j
  · exact (mem_candPaths.1 (retainedPaths_subset_cand (by omega) s₀ hφ)).2 j' a hj' hlt ha
  · have heq : j' = j := by omega
    have ha0 : a = 0 := by omega
    subst heq; subst ha0
    simpa [subpathMap_self] using hφ

lemma retainedPaths_one_light (H : Host) {η : ℕ} (hη : 2 ≤ η) (s₀ : Bool)
    (y : (pathTree 1 s₀).Leaf → H.V) :
    IsLight H (pathTree 1 s₀) η (retainedPaths H η 1 s₀) y := by
  let T := pathTree 1 s₀
  have hall_leaf : ∀ u : T.V, T.IsLeaf u := fun u =>
    (pathTree_isLeaf_iff le_rfl s₀ u).2 (by omega)
  have hcard : (T.leafClass (retainedPaths H η 1 s₀) y).card ≤ 1 := by
    refine Finset.card_le_one.2 fun φ₁ h₁ φ₂ h₂ => ?_
    have e₁ := (Finset.mem_filter.1 h₁).2
    have e₂ := (Finset.mem_filter.1 h₂).2
    funext u
    have := congrFun (e₁.trans e₂.symm) ⟨u, hall_leaf u⟩
    exact this
  have hwt : ∀ φ : T.V → H.V, treeWeight H T φ = 1 := by
    intro φ
    refine Finset.prod_eq_one fun u _ => ?_
    have hd : T.graph.degree u = 1 := hall_leaf u
    simp [hd]
  rw [IsLight, famWeight, Finset.sum_congr rfl (fun φ _ => hwt φ), Finset.sum_const, nsmul_eq_mul,
    mul_one, pathTree_edges, threshold]
  have hηR : (2 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hcR : ((T.leafClass (retainedPaths H η 1 s₀) y).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  norm_num
  linarith

lemma retainedPaths_light (H : Host) {η j : ℕ} (hj : 1 ≤ j) (hη : 2 ≤ η) (s₀ : Bool)
    (y : (pathTree j s₀).Leaf → H.V) :
    IsLight H (pathTree j s₀) η (retainedPaths H η j s₀) y := by
  by_cases hj2 : 2 ≤ j
  · let T := pathTree j s₀
    by_cases hne : (T.leafClass (retainedPaths H η j s₀) y).Nonempty
    · obtain ⟨φ, hφ⟩ := hne
      obtain ⟨hφR, hφy⟩ := Finset.mem_filter.1 hφ
      have hnh := ((mem_retainedPaths_of_two_le hj2).1 hφR).2
      rw [hφy, IsHeavy, not_le] at hnh
      have hsub : T.leafClass (retainedPaths H η j s₀) y ⊆
          T.leafClass (candPaths H η j s₀) y :=
        Finset.filter_subset_filter _ (retainedPaths_subset_cand hj s₀)
      exact lt_of_le_of_lt (famWeight_mono hsub) hnh
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [IsLight, hne, famWeight, Finset.sum_empty, threshold]
      exact pow_pos (by exact_mod_cast (by omega : 0 < η)) _
  · have hj1 : j = 1 := by omega
    subst hj1
    exact retainedPaths_one_light H hη s₀ y

private lemma subpathMap_comp_rev {j j' a : ℕ} (ha : a + j' ≤ j) {α : Type*}
    (φ : Fin (j + 1) → α) :
    subpathMap j j' a ha (φ ∘ Fin.rev) =
      subpathMap j j' (j - (a + j')) (by omega) φ ∘ Fin.rev := by
  funext i
  simp only [subpathMap, Function.comp_apply]
  congr 1; ext
  simp [Fin.val_rev]; omega

private def pathTreeRev (j : ℕ) (s₀ : Bool) :
    (pathTree j s₀).Iso (pathTree j (pathSide s₀ j)) :=
  pathTree_rev j s₀

private lemma pathTreeRev_leafVec (j : ℕ) (s₀ : Bool) {α : Type} (φ : Fin (j + 1) → α) :
    (pathTree j (pathSide s₀ j)).leafVec (φ ∘ Fin.rev) ∘ (pathTreeRev j s₀).leafEquiv =
      (pathTree j s₀).leafVec φ := by
  funext u
  change φ u.1.rev.rev = φ u.1
  rw [Fin.rev_rev]

lemma retainedPaths_rev_aux (H : Host) (η : ℕ) :
    ∀ (j : ℕ) (s₀ : Bool) (φ : Fin (j + 1) → H.V),
      φ ∈ retainedPaths H η j s₀ → φ ∘ Fin.rev ∈ retainedPaths H η j (pathSide s₀ j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s₀ φ hφ
    cases j with
    | zero => rw [retainedPaths_zero] at hφ; exact (Finset.notMem_empty _ hφ).elim
    | succ m =>
      cases m with
      | zero =>
        rw [mem_retainedPaths_one] at hφ ⊢
        change IsCopy H (pathTree 1 (pathSide s₀ 1)) (φ ∘ (pathTreeRev 1 s₀).symm.toIso)
        exact ((pathTreeRev 1 s₀).symm.isCopy_comp).2 hφ
      | succ n =>
        let j := n + 2
        have hj2 : 2 ≤ j := by omega
        have hcand_imp : ∀ (t : Bool) (ψ : Fin (j + 1) → H.V),
            ψ ∈ candPaths H η j t → ψ ∘ Fin.rev ∈ candPaths H η j (pathSide t j) := by
          intro t ψ hψ
          obtain ⟨hcopy, hsub⟩ := mem_candPaths.1 hψ
          refine mem_candPaths.2 ⟨((pathTreeRev j t).symm.isCopy_comp).2 hcopy, ?_⟩
          intro j' a hj'1 hj'lt ha
          rw [subpathMap_comp_rev ha ψ]
          have hs := hsub j' (j - (a + j')) hj'1 hj'lt (by omega)
          have hrev := ih j' hj'lt (pathSide t (j - (a + j'))) _ hs
          have hside : pathSide (pathSide t (j - (a + j'))) j' = pathSide (pathSide t j) a := by
            rw [pathSide_add, show j - (a + j') + j' = j - a by omega, pathSide_sub t (by omega)]
          rwa [hside] at hrev
        have himg : (candPaths H η j (pathSide s₀ j)).image
            (fun ψ => ψ ∘ (pathTreeRev j s₀).toIso) = candPaths H η j s₀ := by
          ext ψ
          rw [Finset.mem_image]
          constructor
          · rintro ⟨χ, hχ, rfl⟩
            have := hcand_imp (pathSide s₀ j) χ hχ
            rwa [pathSide_self] at this
          · intro hψ
            refine ⟨ψ ∘ Fin.rev, hcand_imp s₀ ψ hψ, ?_⟩
            funext i; change ψ i.rev.rev = ψ i; rw [Fin.rev_rev]
        obtain ⟨hφc, hφnh⟩ := (mem_retainedPaths_of_two_le hj2).1 hφ
        refine (mem_retainedPaths_of_two_le hj2).2 ⟨hcand_imp s₀ φ hφc, ?_⟩
        intro hh
        have hhh := ((pathTreeRev j s₀).isHeavy_image_comp H η
          (candPaths H η j (pathSide s₀ j))
          ((pathTree j (pathSide s₀ j)).leafVec (φ ∘ Fin.rev))).2 hh
        rw [himg, pathTreeRev_leafVec] at hhh
        exact hφnh hhh

lemma retainedPaths_rev {H : Host} {η j : ℕ} {s₀ : Bool} {φ : Fin (j + 1) → H.V} :
    φ ∘ Fin.rev ∈ retainedPaths H η j (pathSide s₀ j) ↔ φ ∈ retainedPaths H η j s₀ := by
  constructor
  · intro h
    have := retainedPaths_rev_aux H η j (pathSide s₀ j) (φ ∘ Fin.rev) h
    rw [pathSide_self] at this
    simpa [Function.comp_def] using this
  · exact retainedPaths_rev_aux H η j s₀ φ

lemma candPaths_rev {H : Host} {η j : ℕ} {s₀ : Bool} {φ : Fin (j + 1) → H.V} :
    φ ∘ Fin.rev ∈ candPaths H η j (pathSide s₀ j) ↔ φ ∈ candPaths H η j s₀ := by
  have imp : ∀ (t : Bool) (ψ : Fin (j + 1) → H.V),
      ψ ∈ candPaths H η j t → ψ ∘ Fin.rev ∈ candPaths H η j (pathSide t j) := by
    intro t ψ hψ
    obtain ⟨hcopy, hsub⟩ := mem_candPaths.1 hψ
    refine mem_candPaths.2 ⟨((pathTree_rev j t).symm.isCopy_comp).2 hcopy, ?_⟩
    intro j' a hj'1 hj'lt ha
    rw [subpathMap_comp_rev ha ψ]
    have hside : pathSide (pathSide t (j - (a + j'))) j' = pathSide (pathSide t j) a := by
      rw [pathSide_add, show j - (a + j') + j' = j - a by omega, pathSide_sub t (by omega)]
    rw [← hside, retainedPaths_rev]
    exact hsub j' (j - (a + j')) hj'1 hj'lt (by omega)
  constructor
  · intro h
    have := imp (pathSide s₀ j) (φ ∘ Fin.rev) h
    rw [pathSide_self] at this
    simpa [Function.comp_def] using this
  · exact imp s₀ φ

lemma badPaths_rev {H : Host} {η j : ℕ} {s₀ : Bool} {φ : Fin (j + 1) → H.V} :
    φ ∘ Fin.rev ∈ badPaths H η j (pathSide s₀ j) ↔ φ ∈ badPaths H η j s₀ := by
  have himg : (candPaths H η j (pathSide s₀ j)).image
      (fun ψ => ψ ∘ (pathTreeRev j s₀).toIso) = candPaths H η j s₀ := by
    ext ψ
    rw [Finset.mem_image]
    constructor
    · rintro ⟨χ, hχ, rfl⟩
      have := candPaths_rev.2 hχ
      rwa [pathSide_self] at this
    · intro hψ
      exact ⟨ψ ∘ Fin.rev, candPaths_rev.2 hψ, funext fun i => by
        change ψ i.rev.rev = ψ i; rw [Fin.rev_rev]⟩
  rw [mem_badPaths, mem_badPaths, candPaths_rev,
    ← (pathTreeRev j s₀).isHeavy_image_comp H η (candPaths H η j (pathSide s₀ j)),
    himg, pathTreeRev_leafVec]

private lemma pathTree_reach_compl {j : ℕ} {u x y : Fin (j + 1)}
    (hx : x ≠ u) (hy : y ≠ u) (hxy : x.val ≤ y.val)
    (hside : y.val < u.val ∨ u.val < x.val) :
    ((pathTree j false).graph.induce ({u}ᶜ : Set (Fin (j + 1)))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  suffices ∀ d (y : Fin (j + 1)) (hy : y ≠ u), y.val = x.val + d →
      (y.val < u.val ∨ u.val < x.val) →
      ((pathTree j false).graph.induce ({u}ᶜ : Set (Fin (j + 1)))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
    this (y.val - x.val) y hy (by omega) hside
  intro d
  induction d with
  | zero =>
    intro y hy hd _
    have : (⟨x, hx⟩ : ({u}ᶜ : Set (Fin (j + 1)))) = ⟨y, hy⟩ :=
      Subtype.ext (Fin.ext (by dsimp; omega))
    rw [this]
  | succ d ih =>
    intro y hy hd hs
    let z : Fin (j + 1) := ⟨x.val + d, by omega⟩
    have hz : z ≠ u := by intro h; have := congrArg Fin.val h; dsimp [z] at this; omega
    have hr := ih z hz rfl (by dsimp [z]; omega)
    have hadj : ((pathTree j false).graph.induce ({u}ᶜ : Set (Fin (j + 1)))).Adj ⟨z, hz⟩ ⟨y, hy⟩ :=
      Or.inl (by dsimp [z]; omega)
    exact hr.trans hadj.reachable

private lemma pathTree_branch_left {j : ℕ} (s₀ : Bool) {u w : Fin (j + 1)}
    (huw : u.val = w.val + 1) :
    (pathTree j s₀).branch u w = pathIcc j 0 u.val := by
  have hadjL : (pathTree j s₀).graph.Adj u w := Or.inr huw.symm
  ext v
  rw [(pathTree j s₀).mem_branch]
  simp only [pathIcc, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
  constructor
  · rintro (rfl | hv)
    · exact le_rfl
    · by_contra hgt
      push Not at hgt
      let w' : Fin (j + 1) := ⟨u.val + 1, by omega⟩
      have hadjR : (pathTree j s₀).graph.Adj u w' := Or.inl rfl
      have hne : w ≠ w' := by intro h; have := congrArg Fin.val h; dsimp [w'] at this; omega
      have hvw : v ∈ (pathTree j s₀).branch u w := (pathTree j s₀).mem_branch.2 (Or.inr hv)
      have hv_ne : v ≠ u := by intro h; subst h; omega
      have hw'_ne : w' ≠ u := by intro h; have := congrArg Fin.val h; dsimp [w'] at this; omega
      have hvw' : v ∈ (pathTree j s₀).branch u w' := by
        rw [(pathTree j s₀).mem_branch]
        exact Or.inr ⟨hv_ne, hw'_ne, (pathTree_reach_compl hw'_ne hv_ne (by dsimp [w']; omega)
          (Or.inr (by dsimp [w']; omega))).symm⟩
      exact hv_ne ((pathTree j s₀).branch_disjoint hadjL hadjR hne hvw hvw')
  · intro hvu
    by_cases heq : v = u
    · exact Or.inl heq
    · have hw_ne : w ≠ u := by intro h; subst h; omega
      have hvlt : v.val < u.val := by
        have : v.val ≠ u.val := fun h => heq (Fin.ext h); omega
      exact Or.inr ⟨heq, hw_ne, pathTree_reach_compl heq hw_ne (by omega) (Or.inl (by omega))⟩

private lemma pathTree_branch_right {j : ℕ} (s₀ : Bool) {u w : Fin (j + 1)}
    (huw : w.val = u.val + 1) :
    (pathTree j s₀).branch u w = pathIcc j u.val j := by
  have hadjR : (pathTree j s₀).graph.Adj u w := Or.inl huw.symm
  ext v
  rw [(pathTree j s₀).mem_branch]
  simp only [pathIcc, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_of_lt_succ v.isLt,
    and_true]
  constructor
  · rintro (rfl | hv)
    · exact le_rfl
    · by_contra hlt
      push Not at hlt
      let w' : Fin (j + 1) := ⟨u.val - 1, by omega⟩
      have hadjL : (pathTree j s₀).graph.Adj u w' := Or.inr (by dsimp [w']; omega)
      have hne : w ≠ w' := by intro h; have := congrArg Fin.val h; dsimp [w'] at this; omega
      have hvw : v ∈ (pathTree j s₀).branch u w := (pathTree j s₀).mem_branch.2 (Or.inr hv)
      have hv_ne : v ≠ u := by intro h; subst h; omega
      have hw'_ne : w' ≠ u := by intro h; have := congrArg Fin.val h; dsimp [w'] at this; omega
      have hvw' : v ∈ (pathTree j s₀).branch u w' := by
        rw [(pathTree j s₀).mem_branch]
        exact Or.inr ⟨hv_ne, hw'_ne, pathTree_reach_compl hv_ne hw'_ne (by dsimp [w']; omega)
          (Or.inl (by dsimp [w']; omega))⟩
      exact hv_ne ((pathTree j s₀).branch_disjoint hadjR hadjL hne hvw hvw')
  · intro huv
    by_cases heq : v = u
    · exact Or.inl heq
    · have hw_ne : w ≠ u := by intro h; subst h; omega
      have hult : u.val < v.val := by
        have : v.val ≠ u.val := fun h => heq (Fin.ext h); omega
      exact Or.inr ⟨heq, hw_ne,
        (pathTree_reach_compl hw_ne heq (by omega) (Or.inr (by omega))).symm⟩

lemma badPaths_admissible (H : Host) {η j : ℕ} (hj : 2 ≤ j) (hη : 2 ≤ η) (s₀ : Bool) :
    IsAdmissible H (pathTree j s₀) η (badPaths H η j s₀) := by
  refine ⟨fun _ hφ => badPaths_subset_copy hφ, ?_⟩
  intro u hu w hw φ _
  have hu_pos : 0 < u.val ∧ u.val < j := by
    have hnl : ¬ (pathTree j s₀).IsLeaf u := by
      rw [BipTree.not_isLeaf_iff _ (by rw [pathTree_edges]; omega)]; exact hu
    rw [pathTree_isLeaf_iff (by omega) s₀ u] at hnl; omega
  have handle : ∀ (j' a : ℕ) (hj'1 : 1 ≤ j') (hj'lt : j' < j) (ha : a + j' ≤ j),
      (pathTree j s₀).branch u w = pathIcc j a (a + j') →
      IsLight H ((pathTree j s₀).branchSub u w hw) η
        (restrictFam ((pathTree j s₀).branch u w) (badPaths H η j s₀))
        (((pathTree j s₀).branchSub u w hw).leafVec
          (restrictMap ((pathTree j s₀).branch u w) φ)) := by
    intro j' a hj'1 hj'lt ha hbr
    let e := (pathSubtreeIso j j' a ha s₀).trans
      (BipTree.subIsoOfEq (pathTree_isSubtree_Icc j s₀ (by omega) ha)
        ((pathTree j s₀).isSubtree_branch hw) hbr.symm)
    rw [← e.isLight_image_comp H η]
    have hsub : (restrictFam ((pathTree j s₀).branch u w) (badPaths H η j s₀)).image
        (fun ψ => ψ ∘ e.toIso) ⊆ retainedPaths H η j' (pathSide s₀ a) := by
      intro ψ hψ
      rcases Finset.mem_image.1 hψ with ⟨χ, hχ, rfl⟩
      rcases Finset.mem_image.1 hχ with ⟨φ', hφ', rfl⟩
      have heq : restrictMap ((pathTree j s₀).branch u w) φ' ∘ e.toIso =
          subpathMap j j' a ha φ' := rfl
      rw [heq]
      exact (mem_candPaths.1 (badPaths_subset_cand H η j s₀ hφ')).2 j' a hj'1 hj'lt ha
    have hlight := retainedPaths_light H hj'1 hη (pathSide s₀ a)
      (((pathTree j s₀).branchSub u w hw).leafVec
        (restrictMap ((pathTree j s₀).branch u w) φ) ∘ e.leafEquiv)
    exact lt_of_le_of_lt (famWeight_mono (Finset.filter_subset_filter _ hsub)) hlight
  rcases hw with hR | hL
  · exact handle (j - u.val) u.val (by omega) (by omega) (by omega)
      (by convert pathTree_branch_right s₀ hR.symm; omega)
  · exact handle u.val 0 (by omega) (by omega) (by omega)
      (by simpa using pathTree_branch_left s₀ hL.symm)

lemma badPaths_heavy (H : Host) (η j : ℕ) (s₀ : Bool) {φ : Fin (j + 1) → H.V}
    (hφ : φ ∈ badPaths H η j s₀) :
    IsHeavy H (pathTree j s₀) η (badPaths H η j s₀) ((pathTree j s₀).leafVec φ) := by
  obtain ⟨_, hheavy⟩ := mem_badPaths.1 hφ
  have heq : (pathTree j s₀).leafClass (badPaths H η j s₀) ((pathTree j s₀).leafVec φ) =
      (pathTree j s₀).leafClass (candPaths H η j s₀) ((pathTree j s₀).leafVec φ) := by
    ext ψ
    simp only [BipTree.leafClass, Finset.mem_filter, mem_badPaths]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hheavy⟩, h2⟩
  rw [IsHeavy, heq]
  exact hheavy

/-- Extract an `η`-robust subfamily `B' ⊆ badPaths H η j s₀` with `O(1 / H.b)` relative loss. -/
theorem exists_robust_badPaths (H : Host) {j η : ℕ} (hj : 2 ≤ j) (hη : 2 * j ^ 2 ≤ η)
    (s₀ : Bool) :
    ∃ B' ⊆ badPaths H η j s₀, IsRobust H (pathTree j s₀) η B' ∧
      famWeight H (pathTree j s₀) (badPaths H η j s₀ \ B') ≤
        2 * ((pathTree j s₀).numExtPairs : ℝ) * (η : ℝ) * treeNorm H (pathTree j s₀) / H.b := by
  have hη2 : 2 ≤ η := by
    have : 2 ≤ 2 * j ^ 2 := by nlinarith
    omega
  exact lem_robust H (pathTree j s₀) (by rwa [pathTree_edges]) (by rwa [pathTree_edges])
    (badPaths_admissible H hj hη2 s₀) (fun _ hφ => badPaths_heavy H η j s₀ hφ)

/-- Simultaneous extraction of `η`-robust subfamilies of `badPaths H η j s₀` for all `2 ≤ j ≤ L`. -/
theorem exists_robust_badPaths_all (H : Host) {L η : ℕ} (hη : 2 * L ^ 2 ≤ η) :
    ∃ B' : (j : ℕ) → Bool → Finset (Fin (j + 1) → H.V),
      ∀ (j : ℕ) (s₀ : Bool), 2 ≤ j → j ≤ L →
        B' j s₀ ⊆ badPaths H η j s₀ ∧
        IsRobust H (pathTree j s₀) η (B' j s₀) ∧
        famWeight H (pathTree j s₀) (badPaths H η j s₀ \ B' j s₀) ≤
          2 * ((pathTree j s₀).numExtPairs : ℝ) * (η : ℝ) * treeNorm H (pathTree j s₀) / H.b := by
  have hstep : ∀ (j : ℕ) (s₀ : Bool),
      ∃ B' : Finset (Fin (j + 1) → H.V),
        2 ≤ j → j ≤ L →
          B' ⊆ badPaths H η j s₀ ∧
          IsRobust H (pathTree j s₀) η B' ∧
          famWeight H (pathTree j s₀) (badPaths H η j s₀ \ B') ≤
            2 * ((pathTree j s₀).numExtPairs : ℝ) * (η : ℝ) * treeNorm H (pathTree j s₀) / H.b := by
    intro j s₀
    by_cases h : 2 ≤ j ∧ j ≤ L
    · have hηj : 2 * j ^ 2 ≤ η := by
        have : j ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left h.2 2
        omega
      obtain ⟨B', hB'⟩ := exists_robust_badPaths H h.1 hηj s₀
      exact ⟨B', fun _ _ => hB'⟩
    · exact ⟨∅, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose B' hB' using hstep
  exact ⟨B', hB'⟩

/-- Every unretained path copy contains a subpath belonging to `badPaths` of length `2 ≤ j' ≤ j`. -/
lemma not_retained_exists_bad {H : Host} {η : ℕ} :
    ∀ {j : ℕ}, 1 ≤ j → ∀ {s₀ : Bool} {φ : Fin (j + 1) → H.V},
      IsCopy H (pathTree j s₀) φ → φ ∉ retainedPaths H η j s₀ →
      ∃ (j' a : ℕ) (ha : a + j' ≤ j), 2 ≤ j' ∧
        subpathMap j j' a ha φ ∈ badPaths H η j' (pathSide s₀ a) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj s₀ φ hcopy hnr
    by_cases hj2 : 2 ≤ j
    · by_cases hcand : φ ∈ candPaths H η j s₀
      · have hheavy : IsHeavy H (pathTree j s₀) η (candPaths H η j s₀)
            ((pathTree j s₀).leafVec φ) := by
          by_contra hnh
          exact hnr ((mem_retainedPaths_of_two_le hj2).2 ⟨hcand, hnh⟩)
        refine ⟨j, 0, by omega, hj2, ?_⟩
        simpa [subpathMap_self] using mem_badPaths.2 ⟨hcand, hheavy⟩
      · rw [mem_candPaths] at hcand
        push Not at hcand
        obtain ⟨j₁, a₁, hj₁1, hj₁lt, ha₁, hnr₁⟩ := hcand hcopy
        obtain ⟨j₂, a₂, ha₂, hj₂, hbad⟩ := ih j₁ hj₁lt hj₁1 (hcopy.subpath ha₁) hnr₁
        refine ⟨j₂, a₁ + a₂, by omega, hj₂, ?_⟩
        rwa [← subpathMap_subpathMap ha₁ ha₂ φ, ← pathSide_add s₀ a₁ a₂]
    · have hj1 : j = 1 := by omega
      subst hj1
      exact (hnr (mem_retainedPaths_one.2 hcopy)).elim

/-- Projection bound for any subtree of `T` isomorphic to a fixed `BipTree T'`. -/
lemma famWeight_iso_sub_le {H : Host} {T T' : BipTree} {S : Finset T.V} (hS : T.IsSubtree S)
    (e : T'.Iso (T.sub S hS)) {F : Finset (T.V → H.V)} (hF : ∀ φ ∈ F, IsSideHom H T φ)
    (D : Finset (T'.V → H.V)) :
    famWeight H T (F.filter fun φ => restrictMap S φ ∘ e.toIso ∈ D) / treeNorm H T ≤
      famWeight H T' D / treeNorm H T' := by
  let B : Finset (S → H.V) := D.image fun ψ => ψ ∘ e.symm.toIso
  have heq : (F.filter fun φ => restrictMap S φ ∘ e.toIso ∈ D) =
      (F.filter fun φ => restrictMap S φ ∈ B) := by
    ext φ
    simp only [Finset.mem_filter, B, Finset.mem_image]
    constructor
    · rintro ⟨hφ, hD⟩
      exact ⟨hφ, restrictMap S φ ∘ e.toIso, hD, funext fun x => by simp [BipTree.Iso.symm]⟩
    · rintro ⟨hφ, ψ, hψ, hcomp⟩
      refine ⟨hφ, ?_⟩
      have : restrictMap S φ ∘ e.toIso = ψ := by
        funext x; rw [← hcomp]; simp [BipTree.Iso.symm]
      rwa [this]
  rw [heq]
  calc famWeight H T (F.filter fun φ => restrictMap S φ ∈ B) / treeNorm H T
      ≤ famWeight H (T.sub S hS) B / treeNorm H (T.sub S hS) :=
        famWeight_restrict_le H T hS hF B
    _ = famWeight H T' D / treeNorm H T' := by
        rw [e.symm.famWeight_image_comp H D, e.symm.treeNorm_eq H]

/-- Projection bound for a contiguous subpath of `pathTree j s₀`. -/
lemma famWeight_subpath_le {H : Host} {j j' a : ℕ} (ha : a + j' ≤ j) (s₀ : Bool)
    {F : Finset (Fin (j + 1) → H.V)} (hF : ∀ φ ∈ F, IsSideHom H (pathTree j s₀) φ)
    (D : Finset (Fin (j' + 1) → H.V)) :
    famWeight H (pathTree j s₀) (F.filter fun φ => subpathMap j j' a ha φ ∈ D) /
        treeNorm H (pathTree j s₀) ≤
      famWeight H (pathTree j' (pathSide s₀ a)) D / treeNorm H (pathTree j' (pathSide s₀ a)) :=
  famWeight_iso_sub_le (pathTree_isSubtree_Icc j s₀ (by omega) ha)
    (pathSubtreeIso j j' a ha s₀) hF D

/-- Dimensionless upper-bound factor for the total `B_j' \ B'_j'` loss along a `j`-edge path. -/
noncomputable def pathLossFactor (j : ℕ) : ℝ :=
  ∑ j' ∈ Finset.Icc 2 j, ∑ a ∈ Finset.range (j + 1),
    if a + j' ≤ j then 2 * ((pathTree j' (pathSide false a)).numExtPairs : ℝ) else 0

lemma pathLossFactor_nonneg (j : ℕ) : 0 ≤ pathLossFactor j := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

/-- Sum of weights of retained `j`-edge paths is bounded by `|V_{s₀}| · |V_{s_j}| · threshold η j`. -/
lemma famWeight_retainedPaths_le (H : Host) {η j : ℕ} (hj : 1 ≤ j) (hη : 2 ≤ η) (s₀ : Bool) :
    famWeight H (pathTree j s₀) (retainedPaths H η j s₀) ≤
      ((Finset.univ.filter fun v : H.V => H.side v = s₀).card : ℝ) *
        ((Finset.univ.filter fun v : H.V => H.side v = pathSide s₀ j).card : ℝ) *
        threshold η j := by
  let T := pathTree j s₀
  let R := retainedPaths H η j s₀
  let S₀ := Finset.univ.filter fun v : H.V => H.side v = s₀
  let S₁ := Finset.univ.filter fun v : H.V => H.side v = pathSide s₀ j
  have hmaps : ∀ φ ∈ R, (φ 0, φ (Fin.last j)) ∈ S₀ ×ˢ S₁ := by
    intro φ hφ
    have hcopy := retainedPaths_subset_copy hφ
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hcopy.1.1 0⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hcopy.1.1 (Fin.last j)⟩⟩
  rw [famWeight, ← Finset.sum_fiberwise_of_maps_to hmaps (fun φ => treeWeight H T φ)]
  have hterm : ∀ p ∈ S₀ ×ˢ S₁,
      ∑ φ ∈ R.filter (fun φ => (φ 0, φ (Fin.last j)) = p), treeWeight H T φ ≤
        threshold η j := by
    intro p _
    let y : T.Leaf → H.V := fun u => if u.1.val = 0 then p.1 else p.2
    have hfeq : R.filter (fun φ => (φ 0, φ (Fin.last j)) = p) = T.leafClass R y := by
      ext φ
      simp only [Finset.mem_filter, BipTree.leafClass]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · intro hp
        funext u
        rcases (pathTree_isLeaf_iff hj s₀ u.1).1 u.2 with h0 | hlast
        · simp [BipTree.leafVec, y, show u.1 = 0 from Fin.ext h0, ← (Prod.mk.inj hp).1]
        · simp [BipTree.leafVec, y, show u.1 = Fin.last j from Fin.ext hlast,
            show j ≠ 0 by omega, ← (Prod.mk.inj hp).2]
      · intro hy
        have h0leaf : T.IsLeaf 0 := (pathTree_isLeaf_iff hj s₀ 0).2 (Or.inl rfl)
        have hjleaf : T.IsLeaf (Fin.last j) := (pathTree_isLeaf_iff hj s₀ (Fin.last j)).2 (Or.inr rfl)
        have e0 := congrFun hy ⟨0, h0leaf⟩
        have ej := congrFun hy ⟨Fin.last j, hjleaf⟩
        simp only [BipTree.leafVec, y, Fin.val_zero, ↓reduceIte, Fin.val_last,
          show j ≠ 0 by omega] at e0 ej
        exact Prod.ext e0 ej
    rw [hfeq, show threshold η j = threshold η T.edges by rw [pathTree_edges]]
    exact (retainedPaths_light H hj hη s₀ y).le
  calc ∑ p ∈ S₀ ×ˢ S₁, ∑ φ ∈ R.filter (fun φ => (φ 0, φ (Fin.last j)) = p), treeWeight H T φ
      ≤ ∑ _p ∈ S₀ ×ˢ S₁, threshold η j := Finset.sum_le_sum hterm
    _ = ((S₀.card : ℝ) * (S₁.card : ℝ)) * threshold η j := by
        simp [Finset.card_product]

/-! ## Section 3: Greedy multigraph subdivision embedding -/

/-- Pick a simple `L`-edge path between `(L, h)`-linked vertices whose interior avoids `U`. -/
lemma IsLinked.exists_path_avoid {W : Type} {G : SimpleGraph W} {L h : ℕ} {u v : W}
    (hlink : IsLinked G L h u v) {U : Finset W} (hU : U.card < h) :
    ∃ p : Fin (L + 1) → W, IsSimplePath G L u v p ∧
      ∀ i : Fin (L + 1), 0 < i.val → i.val < L → p i ∉ U := by
  classical
  obtain ⟨_, P, hP, hPdisj⟩ := hlink
  by_contra hall
  push Not at hall
  have hhit : ∀ r : Fin h, ∃ i : Fin (L + 1), 0 < i.val ∧ i.val < L ∧ P r i ∈ U := fun r =>
    hall (P r) (hP r)
  choose idx hidx using hhit
  let g : Fin h → W := fun r => P r (idx r)
  have hginj : Function.Injective g := by
    intro r₁ r₂ heq
    by_contra hne
    exact hPdisj r₁ r₂ hne (idx r₁) (idx r₂) (hidx r₁).1 (hidx r₁).2.1
      (hidx r₂).1 (hidx r₂).2.1 heq
  have hsub : (Finset.univ : Finset (Fin h)).image g ⊆ U := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩
    exact (hidx r).2.2
  have hle : h ≤ U.card := by
    calc h = (Finset.univ : Finset (Fin h)).card := by simp
      _ = ((Finset.univ : Finset (Fin h)).image g).card :=
          (Finset.card_image_of_injective _ hginj).symm
      _ ≤ U.card := Finset.card_le_card hsub
  omega

/-- Greedily embed the `(2k)`-subdivision of a finite loopless multigraph `F` from an injective
map sending every edge of `F` to a `(2k, h)`-linked pair in `G`. -/
theorem exists_subdivision_copy_of_linked {V E : Type} [Fintype V] [Fintype E]
    (F : Multigraph V E) {k h : ℕ} (hk : 1 ≤ k)
    (hh : Fintype.card V + Fintype.card E * (2 * k - 1) ≤ h)
    {W : Type} (G : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f)
    (hlink : ∀ e : E, IsLinked G (2 * k) h (f (F.src e)) (f (F.dst e))) :
    Nonempty ((subdivision F (2 * k)).Copy G) := by
  classical
  have hchoose : ∀ S : Finset E,
      ∃ path : ∀ e : E, e ∈ S → Fin (2 * k + 1) → W,
        (∀ e (he : e ∈ S), IsSimplePath G (2 * k) (f (F.src e)) (f (F.dst e)) (path e he)) ∧
        (∀ e (he : e ∈ S), ∀ i : Fin (2 * k + 1), 0 < i.val → i.val < 2 * k →
          ∀ v : V, path e he i ≠ f v) ∧
        (∀ e₁ (h₁ : e₁ ∈ S) e₂ (h₂ : e₂ ∈ S), e₁ ≠ e₂ → ∀ i₁ i₂ : Fin (2 * k + 1),
          0 < i₁.val → i₁.val < 2 * k → 0 < i₂.val → i₂.val < 2 * k →
          path e₁ h₁ i₁ ≠ path e₂ h₂ i₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert e₀ S he₀ ih =>
      obtain ⟨path, hpath, hbranch, hpair⟩ := ih
      let intIdx : Finset (Fin (2 * k + 1)) :=
        (Finset.univ : Finset (Fin (2 * k - 1))).image fun i => ⟨i.val + 1, by omega⟩
      have hint_card : intIdx.card ≤ 2 * k - 1 := Finset.card_image_le.trans (by simp)
      let U : Finset W :=
        (Finset.univ : Finset V).image f ∪
          S.attach.biUnion fun e => intIdx.image (path e.1 e.2)
      have hScard : S.card + 1 ≤ Fintype.card E := by
        rw [← Finset.card_insert_of_notMem he₀]
        exact Finset.card_le_univ _
      have hU_card : U.card < h := by
        have h1 : ((Finset.univ : Finset V).image f).card ≤ Fintype.card V :=
          Finset.card_image_le.trans (by simp)
        have h2 : (S.attach.biUnion fun e => intIdx.image (path e.1 e.2)).card ≤
            S.card * (2 * k - 1) := by
          calc _ ≤ ∑ e ∈ S.attach, (intIdx.image (path e.1 e.2)).card := Finset.card_biUnion_le
            _ ≤ ∑ _e ∈ S.attach, (2 * k - 1) :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hint_card
            _ = S.card * (2 * k - 1) := by simp
        have h3 : U.card ≤ Fintype.card V + S.card * (2 * k - 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
        have h4 : (S.card + 1) * (2 * k - 1) ≤ Fintype.card E * (2 * k - 1) :=
          Nat.mul_le_mul_right _ hScard
        rw [Nat.add_mul, Nat.one_mul] at h4
        omega
      obtain ⟨p₀, hp₀, hp₀U⟩ := (hlink e₀).exists_path_avoid hU_card
      let path' : ∀ e : E, e ∈ insert e₀ S → Fin (2 * k + 1) → W := fun e he =>
        if h : e = e₀ then p₀ else path e (Finset.mem_of_mem_insert_of_ne he h)
      have hp₀_branch : ∀ i : Fin (2 * k + 1), 0 < i.val → i.val < 2 * k →
          ∀ v : V, p₀ i ≠ f v := by
        intro i hi0 hik v heq
        exact hp₀U i hi0 hik (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨v, Finset.mem_univ _, heq.symm⟩))
      have hp₀_pair : ∀ e (he : e ∈ S), ∀ i₁ i₂ : Fin (2 * k + 1),
          0 < i₁.val → i₁.val < 2 * k → 0 < i₂.val → i₂.val < 2 * k →
          p₀ i₁ ≠ path e he i₂ := by
        intro e he i₁ i₂ h10 h1k h20 h2k heq
        apply hp₀U i₁ h10 h1k
        rw [heq]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨e, he⟩, Finset.mem_attach _ _,
          Finset.mem_image.2 ⟨i₂, Finset.mem_image.2
            ⟨⟨i₂.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩, rfl⟩⟩)
      refine ⟨path', ?_, ?_, ?_⟩
      · intro e he
        dsimp [path']; split_ifs with h
        · subst h; exact hp₀
        · exact hpath e _
      · intro e he i hi0 hik v
        dsimp [path']; split_ifs
        · exact hp₀_branch i hi0 hik v
        · exact hbranch e _ i hi0 hik v
      · intro e₁ h₁ e₂ h₂ hne i₁ i₂ h10 h1k h20 h2k
        dsimp [path']; split_ifs with he₁ he₂ he₂
        · exact (hne (he₁.trans he₂.symm)).elim
        · exact hp₀_pair e₂ _ i₁ i₂ h10 h1k h20 h2k
        · exact (hp₀_pair e₁ _ i₂ i₁ h20 h2k h10 h1k).symm
        · exact hpair e₁ _ e₂ _ hne i₁ i₂ h10 h1k h20 h2k
  obtain ⟨path, hpath, hbranch, hpair⟩ := hchoose Finset.univ
  let p : E → Fin (2 * k + 1) → W := fun e => path e (Finset.mem_univ e)
  let g : V ⊕ (E × Fin (2 * k - 1)) → W := fun x =>
    match x with
    | .inl v => f v
    | .inr (e, i) => p e ⟨i.val + 1, by omega⟩
  have hginj : Function.Injective g := by
    rintro (v₁ | ⟨e₁, i₁⟩) (v₂ | ⟨e₂, i₂⟩) heq
    · exact congrArg Sum.inl (hf heq)
    · exact (hbranch e₂ (Finset.mem_univ e₂) ⟨i₂.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) v₁ heq.symm).elim
    · exact (hbranch e₁ (Finset.mem_univ e₁) ⟨i₁.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) v₂ heq).elim
    · by_cases he : e₁ = e₂
      · subst he
        have hi := congrArg Fin.val ((hpath e₁ (Finset.mem_univ e₁)).1 heq)
        dsimp at hi
        exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by omega : i₁.val = i₂.val)))
      · exact (hpair e₁ (Finset.mem_univ e₁) e₂ (Finset.mem_univ e₂) he
          ⟨i₁.val + 1, by omega⟩ ⟨i₂.val + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) heq).elim
  have hadj_lr : ∀ (v : V) (e : E) (i : Fin (2 * k - 1)),
      (v = F.src e ∧ i.val = 0) ∨ (v = F.dst e ∧ i.val + 2 = 2 * k) →
      G.Adj (f v) (p e ⟨i.val + 1, by omega⟩) := by
    intro v e i hor
    have hpe := hpath e (Finset.mem_univ e)
    rcases hor with ⟨rfl, hi0⟩ | ⟨rfl, hil⟩
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)) = (⟨0, by omega⟩ : Fin (2 * k)).succ :=
        Fin.ext (by dsimp; omega)
      rw [← hpe.2.1, h1]
      exact hpe.2.2.2 ⟨0, by omega⟩
    · have h2 := hpe.2.2.2 ⟨2 * k - 1, by omega⟩
      have h1 : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)).succ = Fin.last (2 * k) :=
        Fin.ext (by dsimp [Fin.last]; omega)
      have h0 : (⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)) =
          (⟨2 * k - 1, by omega⟩ : Fin (2 * k)).castSucc := Fin.ext (by dsimp; omega)
      rw [← hpe.2.2.1, ← h1, h0]
      exact h2.symm
  refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
  rintro (v₁ | ⟨e₁, i₁⟩) (v₂ | ⟨e₂, i₂⟩) hadj
  · exact hadj.elim
  · exact hadj_lr v₁ e₂ i₂ hadj
  · exact (hadj_lr v₂ e₁ i₁ hadj).symm
  · rcases hadj with ⟨rfl, h1 | h2⟩
    · have hpe := hpath e₁ (Finset.mem_univ e₁)
      have hs : (⟨i₂.val + 1, by omega⟩ : Fin (2 * k + 1)) =
          (⟨i₁.val + 1, by omega⟩ : Fin (2 * k)).succ := Fin.ext (by dsimp; omega)
      rw [show g (.inr (e₁, i₂)) = p e₁ (⟨i₁.val + 1, by omega⟩ : Fin (2 * k)).succ from
        congrArg (p e₁) hs]
      exact hpe.2.2.2 ⟨i₁.val + 1, by omega⟩
    · have hpe := hpath e₁ (Finset.mem_univ e₁)
      have hs : (⟨i₁.val + 1, by omega⟩ : Fin (2 * k + 1)) =
          (⟨i₂.val + 1, by omega⟩ : Fin (2 * k)).succ := Fin.ext (by dsimp; omega)
      rw [show g (.inr (e₁, i₁)) = p e₁ (⟨i₂.val + 1, by omega⟩ : Fin (2 * k)).succ from
        congrArg (p e₁) hs]
      exact (hpe.2.2.2 ⟨i₂.val + 1, by omega⟩).symm

/-- If `G` is `F^{(2k)}`-free, the `(2k, h)`-linked graph on `G` has no clique of size `|V(F)|`. -/
lemma linkedGraph_cliqueFree {V E : Type} [Fintype V] [Fintype E]
    (F : Multigraph V E) {k h : ℕ} (hk : 1 ≤ k)
    (hh : Fintype.card V + Fintype.card E * (2 * k - 1) ≤ h)
    {W : Type} (G : SimpleGraph W)
    (hno : IsEmpty ((subdivision F (2 * k)).Copy G)) :
    (linkedGraph G (2 * k) h).CliqueFree (Fintype.card V) := by
  intro S hS
  have he : V ≃ S := Fintype.equivOfCardEq (by simp [hS.2])
  let f : V → W := fun v => (he v).1
  have hfinj : Function.Injective f := fun v₁ v₂ h => he.injective (Subtype.ext h)
  have hlink : ∀ e : E, IsLinked G (2 * k) h (f (F.src e)) (f (F.dst e)) := by
    intro e
    exact hS.1 (he (F.src e)).2 (he (F.dst e)).2 (fun h => F.loopless e (hfinj h))
  exact hno.elim (exists_subdivision_copy_of_linked F hk hh G f hfinj hlink).some

/-! ## Section 4: Theorem 1 (subdivisions of multigraphs) -/

/-- Iterative edge pruning eliminating edges incident to too few `R`-nonneighbors. -/
private lemma exists_pruned_edges (H : Host) {p : ℕ} (hp : 2 ≤ p)
    (R : SimpleGraph H.V) [DecidableRel R.Adj] (hfree : R.CliqueFree p)
    {ε : ℝ} (hε : 0 < ε) (hεp : 2 * ((p - 1 : ℕ) : ℝ) * ε ≤ 1 / 8)
    (hb : 8 * ((p - 1 : ℕ) : ℝ) ≤ H.b) :
    ∃ G' : SimpleGraph H.V, ∃ _ : DecidableRel G'.Adj,
      G' ≤ H.graph ∧
      H.edgeCount / 2 ≤ (G'.edgeFinset.card : ℝ) ∧
      ∀ u x : H.V, G'.Adj u x →
        ε * H.degR u ≤ ((Finset.univ.filter fun y : H.V =>
          G'.Adj u y ∧ y ≠ x ∧ ¬ R.Adj x y).card : ℝ) := by
  let Inv : ∀ (G' : SimpleGraph H.V) [DecidableRel G'.Adj], (H.V → List H.V) → Prop :=
    fun G' _ del =>
      G' ≤ H.graph ∧
      (∀ u, (del u).Nodup) ∧
      (∀ u x, x ∈ del u → ¬ G'.Adj u x) ∧
      (∀ u (i : Fin (del u).length),
        ((Finset.univ.filter fun j : Fin (del u).length =>
            i < j ∧ ¬ R.Adj (del u)[i] (del u)[j]).card : ℝ) +
          ((Finset.univ.filter fun y : H.V =>
            G'.Adj u y ∧ ¬ R.Adj (del u)[i] y).card : ℝ) < ε * H.degR u) ∧
      H.graph.edgeFinset.card ≤ G'.edgeFinset.card + ∑ u : H.V, (del u).length
  have hrun : ∀ (m : ℕ) (G' : SimpleGraph H.V) [DecidableRel G'.Adj] (del : H.V → List H.V),
      G'.edgeFinset.card = m → Inv G' del →
      ∃ G'' : SimpleGraph H.V, ∃ _ : DecidableRel G''.Adj,
        G'' ≤ H.graph ∧
        H.edgeCount / 2 ≤ (G''.edgeFinset.card : ℝ) ∧
        ∀ u x : H.V, G''.Adj u x →
          ε * H.degR u ≤ ((Finset.univ.filter fun y : H.V =>
            G''.Adj u y ∧ y ≠ x ∧ ¬ R.Adj x y).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G' _ del hcard ⟨hle, hnodup, hdisj, hcnt, hedge⟩
      by_cases hbad : ∃ u x : H.V, G'.Adj u x ∧
          ((Finset.univ.filter fun y : H.V =>
            G'.Adj u y ∧ y ≠ x ∧ ¬ R.Adj x y).card : ℝ) < ε * H.degR u
      · obtain ⟨u, x, hux, hlt⟩ := hbad
        let G'' : SimpleGraph H.V := {
          Adj := fun a b => G'.Adj a b ∧ s(a, b) ≠ s(u, x)
          symm := ⟨fun _ _ hab => ⟨hab.1.symm, fun h => hab.2 (Sym2.eq_swap.trans h)⟩⟩
          loopless := ⟨fun a ha => G'.loopless.irrefl a ha.1⟩
        }
        let del' : H.V → List H.V := Function.update del u (del u ++ [x])
        have hux_mem : s(u, x) ∈ G'.edgeFinset := SimpleGraph.mem_edgeFinset.2 hux
        have hedge_eq : G''.edgeFinset = G'.edgeFinset.erase s(u, x) := by
          ext e
          refine Sym2.ind (fun a b => ?_) e
          simp [G'', SimpleGraph.mem_edgeFinset, and_comm]
        have hcard'' : G''.edgeFinset.card = m - 1 := by
          rw [hedge_eq, Finset.card_erase_of_mem hux_mem, hcard]
        have hcard_pos : 0 < m := hcard ▸ Finset.card_pos.2 ⟨s(u, x), hux_mem⟩
        have hG''u : ∀ y : H.V, G''.Adj u y ↔ G'.Adj u y ∧ y ≠ x := by
          intro y
          change (G'.Adj u y ∧ s(u, y) ≠ s(u, x)) ↔ G'.Adj u y ∧ y ≠ x
          refine and_congr_right fun huy => ?_
          have hne_uy : y ≠ u := fun h => G'.loopless.irrefl u (h ▸ huy)
          simp [hne_uy]
        have hinv'' : Inv G'' del' := by
          refine ⟨fun _ _ h => hle h.1, ?_, ?_, ?_, ?_⟩
          · intro v
            by_cases hvu : v = u
            · subst hvu
              simp only [del', Function.update_self, List.nodup_append, List.nodup_singleton,
                List.mem_singleton, forall_eq]
              exact ⟨hnodup v, True.intro, fun a ha heq => hdisj v x (heq ▸ ha) hux⟩
            · simp [del', hvu, hnodup v]
          · intro v y hy hadj
            by_cases hvu : v = u
            · subst hvu
              simp only [del', Function.update_self, List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl
              · exact hdisj v y hy hadj.1
              · exact hadj.2 rfl
            · simp only [del', Function.update_of_ne hvu] at hy
              exact hdisj v y hy hadj.1
          · intro v i
            by_cases hvu : v = u
            · subst hvu
              let l := del v
              have hlen_del : (del' v).length = l.length + 1 := by
                simp [del', l]
              by_cases hlast : i.val < l.length
              · let i₀ : Fin l.length := ⟨i.val, hlast⟩
                have hget_i : (del' v)[i] = l[i₀] := by
                  simp only [Fin.getElem_fin, del', Function.update_self,
                    List.getElem_append_left hlast, i₀, l]
                let A := Finset.univ.filter fun j : Fin (del' v).length =>
                  i < j ∧ ¬ R.Adj (del' v)[i] (del' v)[j]
                let A₀ := Finset.univ.filter fun j : Fin l.length =>
                  i₀ < j ∧ ¬ R.Adj l[i₀] l[j]
                let B := Finset.univ.filter fun y : H.V => G''.Adj v y ∧ ¬ R.Adj (del' v)[i] y
                let B₀ := Finset.univ.filter fun y : H.V => G'.Adj v y ∧ ¬ R.Adj l[i₀] y
                have hAB : A.card + B.card ≤ A₀.card + B₀.card := by
                  let emb : Fin l.length ↪ Fin (del' v).length :=
                    ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
                  by_cases hRix : ¬ R.Adj l[i₀] x
                  · let jlast : Fin (del' v).length := ⟨l.length, by omega⟩
                    have hAsub : A ⊆ insert jlast (A₀.map emb) := by
                      intro j hj
                      obtain ⟨hij, hRj⟩ := (Finset.mem_filter.1 hj).2
                      by_cases hjlt : j.val < l.length
                      · refine Finset.mem_insert_of_mem (Finset.mem_map.2
                          ⟨⟨j.val, hjlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
                            Fin.ext rfl⟩)
                        · exact hij
                        · rwa [hget_i, show (del' v)[j] = l[j.val] by
                            simp only [Fin.getElem_fin, del', Function.update_self,
                              List.getElem_append_left hjlt, l]] at hRj
                      · exact Finset.mem_insert.2 (Or.inl (Fin.ext (by dsimp [jlast]; omega)))
                    have hAcard : A.card ≤ A₀.card + 1 :=
                      (Finset.card_le_card hAsub).trans
                        ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
                    have hBsub : B ⊆ B₀.erase x := by
                      intro y hy
                      obtain ⟨hvy, hRy⟩ := (Finset.mem_filter.1 hy).2
                      obtain ⟨hvy', hyx⟩ := (hG''u y).1 hvy
                      rw [hget_i] at hRy
                      exact Finset.mem_erase.2 ⟨hyx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvy', hRy⟩⟩
                    have hxB₀ : x ∈ B₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hux, hRix⟩
                    have hBcard : B.card ≤ B₀.card - 1 :=
                      (Finset.card_le_card hBsub).trans (by rw [Finset.card_erase_of_mem hxB₀])
                    have hB₀pos : 1 ≤ B₀.card := Finset.card_pos.2 ⟨x, hxB₀⟩
                    omega
                  · have hAsub : A ⊆ A₀.map emb := by
                      intro j hj
                      obtain ⟨hij, hRj⟩ := (Finset.mem_filter.1 hj).2
                      by_cases hjlt : j.val < l.length
                      · refine Finset.mem_map.2
                          ⟨⟨j.val, hjlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, ?_⟩,
                            Fin.ext rfl⟩
                        rwa [hget_i, show (del' v)[j] = l[j.val] by
                          simp only [Fin.getElem_fin, del', Function.update_self,
                            List.getElem_append_left hjlt, l]] at hRj
                      · exfalso; apply hRix
                        have hjeq : j.val = l.length := by omega
                        have hget_j : (del' v)[j] = x := by
                          simp only [Fin.getElem_fin, del', Function.update_self, hjeq, l,
                            List.getElem_concat_length]
                        rwa [hget_i, hget_j] at hRj
                    have hBsub : B ⊆ B₀ := by
                      intro y hy
                      obtain ⟨hvy, hRy⟩ := (Finset.mem_filter.1 hy).2
                      rw [hget_i] at hRy
                      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvy.1, hRy⟩
                    have hAcard : A.card ≤ A₀.card :=
                      (Finset.card_le_card hAsub).trans (by rw [Finset.card_map])
                    have hBcard : B.card ≤ B₀.card := Finset.card_le_card hBsub
                    omega
                have hABR : (A.card : ℝ) + (B.card : ℝ) ≤ (A₀.card : ℝ) + (B₀.card : ℝ) := by
                  exact_mod_cast hAB
                exact lt_of_le_of_lt hABR (hcnt v i₀)
              · have hieq : i.val = l.length := by omega
                have hget_i : (del' v)[i] = x := by
                  simp only [Fin.getElem_fin, del', Function.update_self, hieq, l,
                    List.getElem_concat_length]
                have hA0 : (Finset.univ.filter fun j : Fin (del' v).length =>
                    i < j ∧ ¬ R.Adj (del' v)[i] (del' v)[j]) = ∅ := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, not_and]
                  intro hij
                  have : i.val < j.val := hij; omega
                have hBeq : (Finset.univ.filter fun y : H.V =>
                    G''.Adj v y ∧ ¬ R.Adj (del' v)[i] y) =
                    (Finset.univ.filter fun y : H.V => G'.Adj v y ∧ y ≠ x ∧ ¬ R.Adj x y) := by
                  ext y
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG''u, hget_i, and_assoc]
                rw [hA0, Finset.card_empty, Nat.cast_zero, zero_add, hBeq]
                exact hlt
            · let i₀ : Fin (del v).length := ⟨i.val, by simpa [del', hvu] using i.isLt⟩
              have hget_v : ∀ j : Fin (del' v).length, (del' v)[j] = (del v)[j.val]'(by
                  simpa [del', hvu] using j.isLt) := by
                intro j; simp [del', hvu]
              have hA : (Finset.univ.filter fun j : Fin (del' v).length =>
                  i < j ∧ ¬ R.Adj (del' v)[i] (del' v)[j]).card =
                  (Finset.univ.filter fun j : Fin (del v).length =>
                    i₀ < j ∧ ¬ R.Adj (del v)[i₀] (del v)[j]).card := by
                refine Finset.card_bij
                  (fun j _ => ⟨j.val, by simpa [del', hvu] using j.isLt⟩) ?_ ?_ ?_
                · intro j hj
                  obtain ⟨hij, hRij⟩ := (Finset.mem_filter.1 hj).2
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, hij, by simpa [hget_v, i₀] using hRij⟩
                · intro _ _ _ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
                · intro j hj
                  obtain ⟨hij, hRij⟩ := (Finset.mem_filter.1 hj).2
                  refine ⟨⟨j.val, by simp [del', hvu]⟩, ?_, Fin.ext rfl⟩
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, hij, by simpa [hget_v, i₀] using hRij⟩
              have hB : (Finset.univ.filter fun y : H.V =>
                  G''.Adj v y ∧ ¬ R.Adj (del' v)[i] y).card ≤
                  (Finset.univ.filter fun y : H.V =>
                    G'.Adj v y ∧ ¬ R.Adj (del v)[i₀] y).card := by
                refine Finset.card_le_card fun y hy => ?_
                obtain ⟨hvy, hRy⟩ := (Finset.mem_filter.1 hy).2
                rw [hget_v] at hRy
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvy.1, hRy⟩
              have hAR : ((Finset.univ.filter fun j : Fin (del' v).length =>
                  i < j ∧ ¬ R.Adj (del' v)[i] (del' v)[j]).card : ℝ) +
                  ((Finset.univ.filter fun y : H.V =>
                    G''.Adj v y ∧ ¬ R.Adj (del' v)[i] y).card : ℝ) ≤
                  ((Finset.univ.filter fun j : Fin (del v).length =>
                    i₀ < j ∧ ¬ R.Adj (del v)[i₀] (del v)[j]).card : ℝ) +
                  ((Finset.univ.filter fun y : H.V =>
                    G'.Adj v y ∧ ¬ R.Adj (del v)[i₀] y).card : ℝ) := by
                exact_mod_cast Nat.add_le_add hA.le hB
              exact lt_of_le_of_lt hAR (hcnt v i₀)
          · have hsum : ∑ v : H.V, (del' v).length = (∑ v : H.V, (del v).length) + 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase _ (fun v => (del v).length) (Finset.mem_univ u)]
              have hrest : ∑ v ∈ Finset.univ.erase u, (del' v).length =
                  ∑ v ∈ Finset.univ.erase u, (del v).length :=
                Finset.sum_congr rfl fun v hv => by simp [del', Finset.ne_of_mem_erase hv]
              rw [hrest]; simp [del']; omega
            rw [hsum, hcard'']
            omega
        exact ih (m - 1) (by omega) G'' del' hcard'' hinv''
      · push Not at hbad
        refine ⟨G', inferInstance, hle, ?_, hbad⟩
        have hdel_le : ∀ u : H.V, ((del u).length : ℝ) ≤ (1 / 4 : ℝ) * H.degR u := by
          intro u
          have hinj : Function.Injective (fun i : Fin (del u).length => (del u)[i]) := by
            intro i₁ i₂ heq
            exact Fin.ext ((List.Nodup.getElem_inj_iff (hnodup u)).1 heq)
          have hstep : ∀ i : Fin (del u).length,
              ((Finset.univ.filter fun j : Fin (del u).length =>
                i < j ∧ ¬ R.Adj (del u)[i] (del u)[j]).card : ℝ) ≤ ε * H.degR u := by
            intro i
            have hi := hcnt u i
            have hnn : (0 : ℝ) ≤ ((Finset.univ.filter fun y : H.V =>
                G'.Adj u y ∧ ¬ R.Adj (del u)[i] y).card : ℝ) := Nat.cast_nonneg _
            linarith
          have ht := turan_deletion_bound hp hfree hinj (mul_nonneg hε.le (H.degR_pos u).le) hstep
          have hdu : 8 * ((p - 1 : ℕ) : ℝ) ≤ H.degR u := hb.trans (H.b_le_degR u)
          have h1 : 2 * ((p - 1 : ℕ) : ℝ) * (ε * H.degR u) ≤ (1 / 8 : ℝ) * H.degR u := by
            calc 2 * ((p - 1 : ℕ) : ℝ) * (ε * H.degR u)
                = (2 * ((p - 1 : ℕ) : ℝ) * ε) * H.degR u := by ring
              _ ≤ (1 / 8 : ℝ) * H.degR u := by nlinarith [H.degR_pos u]
          linarith
        have hsum_deg : ∑ u : H.V, H.degR u = 2 * H.edgeCount := by
          have := H.graph.sum_degrees_eq_twice_card_edges
          rw [Host.edgeCount]
          have hcast : ((∑ u : H.V, H.graph.degree u : ℕ) : ℝ) =
              ((2 * H.graph.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast this
          simpa [Host.degR] using hcast
        have hsum_del : (∑ u : H.V, ((del u).length : ℝ)) ≤ H.edgeCount / 2 := by
          calc ∑ u : H.V, ((del u).length : ℝ)
              ≤ ∑ u : H.V, (1 / 4 : ℝ) * H.degR u := Finset.sum_le_sum fun u _ => hdel_le u
            _ = (1 / 4 : ℝ) * ∑ u : H.V, H.degR u := (Finset.mul_sum _ _ _).symm
            _ = H.edgeCount / 2 := by rw [hsum_deg]; ring
        have hedgeR : H.edgeCount ≤ (G'.edgeFinset.card : ℝ) + ∑ u : H.V, ((del u).length : ℝ) := by
          rw [Host.edgeCount]; exact_mod_cast hedge
        linarith
  exact hrun H.graph.edgeFinset.card H.graph (fun _ => []) rfl
    ⟨le_rfl, fun _ => List.nodup_nil, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ i => Fin.elim0 i, by simp⟩

/-- Explicit stationary probability of a `j`-edge path homomorphism (`1 ≤ j`). -/
private lemma pathTree_prob (H : Host) {j : ℕ} (hj : 1 ≤ j) (s₀ : Bool)
    {φ : Fin (j + 1) → H.V} (hφ : IsSideHom H (pathTree j s₀) φ) :
    treeWeight H (pathTree j s₀) φ / treeNorm H (pathTree j s₀) =
      (1 / H.edgeCount) * ∏ i : Fin (j - 1), (H.degR (φ ⟨i.val + 1, by omega⟩))⁻¹ := by
  rw [treeWeight_div_norm H (pathTree j s₀) hφ]
  congr 1
  let I : Finset (Fin (j + 1)) := Finset.univ.filter fun u => 0 < u.val ∧ u.val < j
  rw [← Finset.prod_subset (Finset.subset_univ I)]
  · refine Finset.prod_bij (fun u hu => ⟨u.val - 1, by
      have := (Finset.mem_filter.1 hu).2; omega⟩) (by simp) ?_ ?_ ?_
    · intro u₁ h₁ u₂ h₂ heq
      have := (Finset.mem_filter.1 h₁).2
      have := (Finset.mem_filter.1 h₂).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro i _
      exact ⟨⟨i.val + 1, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos i.val, by dsimp; omega⟩,
        Fin.ext (by simp)⟩
    · intro u hu
      have ⟨h0, hj'⟩ := (Finset.mem_filter.1 hu).2
      have hd : (pathTree j s₀).graph.degree u = 2 := by rw [pathTree_degree]; simp [h0, hj']
      have hu_eq : u = ⟨u.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hd, show (1 : ℤ) - (2 : ℕ) = -1 by norm_num, zpow_neg_one, ← hu_eq]
  · intro u _ huI
    have hnot : u.val = 0 ∨ u.val = j := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at huI; omega
    have hd : (pathTree j s₀).graph.degree u = 1 := (pathTree_isLeaf_iff hj s₀ u).2 hnot
    rw [hd]; simp

/-- Weighted Cauchy--Schwarz inequality for nonnegative weights on a finite set. -/
private lemma weighted_sq_sum_le {α : Type*} (S : Finset α) (p g : α → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) :
    (∑ x ∈ S, p x * g x) ^ 2 ≤ (∑ x ∈ S, p x) * ∑ x ∈ S, p x * g x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, p x * p y * (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      mul_nonneg (mul_nonneg (hp x hx) (hp y hy)) (sq_nonneg _)
  have hexp : ∑ x ∈ S, ∑ y ∈ S, p x * p y * (g x - g y) ^ 2 =
      2 * ((∑ x ∈ S, p x) * ∑ x ∈ S, p x * g x ^ 2) - 2 * (∑ x ∈ S, p x * g x) ^ 2 := by
    have h1 : ∀ x, ∑ y ∈ S, p x * p y * (g x - g y) ^ 2 =
        (p x * g x ^ 2) * (∑ y ∈ S, p y) - 2 * (p x * g x) * (∑ y ∈ S, p y * g y) +
          p x * (∑ y ∈ S, p y * g y ^ 2) := by
      intro x
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  linarith

/-- If every `Q`-tuple in `S` contains a `Good` ordered pair `i < j`, then the total `w`-weight
of `Good` pairs in `S × S` is at least `(∑_{x ∈ S} w x)^2 / Q.choose 2`. -/
private lemma weighted_good_pair_ge {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (Good : α → α → Prop) [DecidableRel Good]
    {Q : ℕ} (hQ : ∀ f : Fin Q → α, (∀ i, f i ∈ S) → ∃ i j : Fin Q, i < j ∧ Good (f i) (f j)) :
    (∑ x ∈ S, w x) ^ 2 ≤
      (Q.choose 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, if Good x y then w x * w y else 0 := by
  let W := ∑ x ∈ S, w x
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hW0 : W = 0
  · rw [show (∑ x ∈ S, w x) = 0 from hW0, zero_pow two_ne_zero]
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun x hx =>
      Finset.sum_nonneg fun y hy => ?_)
    split_ifs
    · exact mul_nonneg (hw x hx) (hw y hy)
    · exact le_rfl
  have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    exact hW0 (by simp [W, he])
  obtain ⟨i₀, j₀, hij₀, _⟩ := hQ (fun _ => x₀) (fun _ => hx₀)
  have hQ2 : 2 ≤ Q := by have : i₀.val < j₀.val := hij₀; omega
  let F : Finset (Fin Q → α) := Fintype.piFinset fun _ : Fin Q => S
  have hWF : W ^ Q = ∑ f ∈ F, ∏ r : Fin Q, w (f r) := by
    rw [show W ^ Q = ∏ _r : Fin Q, ∑ x ∈ S, w x by simp [W], Finset.prod_univ_sum]
  let Pairs : Finset (Fin Q × Fin Q) := Finset.univ.filter fun p => p.1 < p.2
  have hPairs_card : Pairs.card = Q.choose 2 := by
    rw [show Q.choose 2 = ((Finset.univ : Finset (Fin Q)).powersetCard 2).card by simp]
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin Q))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ h₁ p₂ h₂ heq
      have hp₁ : p₁.1 < p₁.2 := (Finset.mem_filter.1 h₁).2
      have hp₂ : p₂.1 < p₂.2 := (Finset.mem_filter.1 h₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin Q)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin Q)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exact (hp₁.ne (h11.trans h21.symm)).elim
      · exact Prod.ext h11 h22
      · exact (hp₁.asymm (by rwa [h12, h21])).elim
      · exact (hp₁.ne (h12.trans h22.symm)).elim
    · intro e he
      rcases Finset.card_eq_two.1 (Finset.mem_powersetCard.1 he).2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  have hpoint : ∀ f ∈ F, ∏ r : Fin Q, w (f r) ≤
      ∑ p ∈ Pairs, if Good (f p.1) (f p.2) then ∏ r : Fin Q, w (f r) else 0 := by
    intro f hf
    have hfS : ∀ r, f r ∈ S := Fintype.mem_piFinset.1 hf
    obtain ⟨i, j, hij, hg⟩ := hQ f hfS
    have hnn : ∀ p ∈ Pairs, 0 ≤ if Good (f p.1) (f p.2) then ∏ r : Fin Q, w (f r) else 0 := by
      intro p _
      split_ifs
      · exact Finset.prod_nonneg fun r _ => hw (f r) (hfS r)
      · exact le_rfl
    calc ∏ r : Fin Q, w (f r)
        = if Good (f (i, j).1) (f (i, j).2) then ∏ r : Fin Q, w (f r) else 0 := by simp [hg]
      _ ≤ ∑ p ∈ Pairs, if Good (f p.1) (f p.2) then ∏ r : Fin Q, w (f r) else 0 :=
          Finset.single_le_sum hnn (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  have hpair_eval : ∀ p ∈ Pairs,
      ∑ f ∈ F, (if Good (f p.1) (f p.2) then ∏ r : Fin Q, w (f r) else 0) =
        W ^ (Q - 2) * ∑ x ∈ S, ∑ y ∈ S, if Good x y then w x * w y else 0 := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := (Finset.mem_filter.1 hp).2.ne
    let Rest : Finset (Fin Q) := (Finset.univ.erase i).erase j
    have hRest_card : Rest.card = Q - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let FR : Finset ({r : Fin Q // r ∈ Rest} → α) := Fintype.piFinset fun _ => S
    have hWRest : W ^ (Q - 2) = ∑ g ∈ FR, ∏ r : {r : Fin Q // r ∈ Rest}, w (g r) := by
      rw [show W ^ (Q - 2) = ∏ _r : {r : Fin Q // r ∈ Rest}, ∑ x ∈ S, w x by
        simp [W, hRest_card], Finset.prod_univ_sum]
    have hprod_split : ∀ f : Fin Q → α,
        ∏ r : Fin Q, w (f r) = w (f i) * w (f j) * ∏ r : {r : Fin Q // r ∈ Rest}, w (f r.1) := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
        ← Finset.prod_coe_sort Rest (fun r => w (f r))]
      ring
    have hsum_eq : ∑ f ∈ F, (if Good (f i) (f j) then ∏ r : Fin Q, w (f r) else 0) =
        ∑ q ∈ FR ×ˢ (S ×ˢ S),
          (∏ r : {r : Fin Q // r ∈ Rest}, w (q.1 r)) *
            if Good q.2.1 q.2.2 then w q.2.1 * w q.2.2 else 0 := by
      refine Finset.sum_bij (fun f _ => (fun r => f r.1, (f i, f j))) ?_ ?_ ?_ ?_
      · intro f hf
        have hfS := Fintype.mem_piFinset.1 hf
        exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun r => hfS r.1,
          Finset.mem_product.2 ⟨hfS i, hfS j⟩⟩
      · intro f₁ _ f₂ _ heq
        rcases Prod.mk.inj heq with ⟨hg, hxy⟩
        rcases Prod.mk.inj hxy with ⟨hx, hy⟩
        funext r
        by_cases hri : r = i
        · subst hri; exact hx
        · by_cases hrj : r = j
          · subst hrj; exact hy
          · exact congrFun hg ⟨r, Finset.mem_erase.2 ⟨hrj, Finset.mem_erase.2 ⟨hri, Finset.mem_univ _⟩⟩⟩
      · rintro ⟨g, x, y⟩ hq
        rcases Finset.mem_product.1 hq with ⟨hg, hxy⟩
        rcases Finset.mem_product.1 hxy with ⟨hx, hy⟩
        have hgS := Fintype.mem_piFinset.1 hg
        let f : Fin Q → α := fun r =>
          if h1 : r = i then x else if h2 : r = j then y else
            g ⟨r, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩⟩
        refine ⟨f, Fintype.mem_piFinset.2 fun r => ?_, ?_⟩
        · dsimp [f]; split_ifs
          · exact hx
          · exact hy
          · exact hgS _
        · refine Prod.ext ?_ (Prod.ext (by simp [f]) (by simp [f, hij.symm]))
          funext ⟨r, hr⟩
          have hrj : r ≠ j := Finset.ne_of_mem_erase hr
          have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [f, hri, hrj]
      · intro f _
        rw [hprod_split f]
        split_ifs <;> ring
    rw [hsum_eq, hWRest, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  have hmain : W ^ Q ≤
      (Q.choose 2 : ℝ) * (W ^ (Q - 2) * ∑ x ∈ S, ∑ y ∈ S, if Good x y then w x * w y else 0) := by
    calc W ^ Q = ∑ f ∈ F, ∏ r : Fin Q, w (f r) := hWF
      _ ≤ ∑ f ∈ F, ∑ p ∈ Pairs, if Good (f p.1) (f p.2) then ∏ r : Fin Q, w (f r) else 0 :=
          Finset.sum_le_sum hpoint
      _ = ∑ p ∈ Pairs, ∑ f ∈ F, if Good (f p.1) (f p.2) then ∏ r : Fin Q, w (f r) else 0 :=
          Finset.sum_comm
      _ = ∑ _p ∈ Pairs, W ^ (Q - 2) * ∑ x ∈ S, ∑ y ∈ S, if Good x y then w x * w y else 0 :=
          Finset.sum_congr rfl hpair_eval
      _ = (Q.choose 2 : ℝ) * (W ^ (Q - 2) * ∑ x ∈ S, ∑ y ∈ S, if Good x y then w x * w y else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul, hPairs_card]
  have hpow : W ^ Q = W ^ (Q - 2) * W ^ 2 := by
    rw [← pow_add, show Q - 2 + 2 = Q by omega]
  have hW2_pos : 0 < W ^ (Q - 2) := pow_pos hW_pos _
  nlinarith

private lemma famWeight_union_le (H : Host) (T : BipTree) (A B : Finset (T.V → H.V)) :
    famWeight H T (A ∪ B) ≤ famWeight H T A + famWeight H T B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := treeWeight H T)
  have hnn : 0 ≤ ∑ φ ∈ A ∩ B, treeWeight H T φ := famWeight_nonneg H T (A ∩ B)
  dsimp only [famWeight] at *; linarith

private lemma famWeight_biUnion_le {ι : Type*} (H : Host) (T : BipTree)
    (s : Finset ι) (f : ι → Finset (T.V → H.V)) :
    famWeight H T (s.biUnion f) ≤ ∑ i ∈ s, famWeight H T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [famWeight]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (famWeight_union_le H T _ _).trans (add_le_add le_rfl ih)

/-- A simple `t`-edge path copy using only edges of `G'` with no `R`-adjacent 2-step endpoints. -/
private def IsAcceptableWalk (H : Host) (G' R : SimpleGraph H.V) (s₀ : Bool) (t : ℕ)
    (w : Fin (t + 1) → H.V) : Prop :=
  IsCopy H (pathTree t s₀) w ∧
    (∀ i : Fin t, G'.Adj (w i.castSucc) (w i.succ)) ∧
    (∀ (i : Fin (t + 1)) (hi : i.val + 2 ≤ t), ¬ R.Adj (w i) (w ⟨i.val + 2, by omega⟩))

/-- Append a vertex `y` to the end of a `t`-edge path map. -/
private def pathSnoc {t : ℕ} {α : Type*} (w : Fin (t + 1) → α) (y : α) : Fin (t + 2) → α :=
  fun i => if _ : i.val ≤ t then w ⟨i.val, by omega⟩ else y

private lemma pathSnoc_of_le {t : ℕ} {α : Type*} (w : Fin (t + 1) → α) (y : α)
    (i : Fin (t + 2)) (h : i.val ≤ t) : pathSnoc w y i = w ⟨i.val, by omega⟩ := by
  simp [pathSnoc, h]

private lemma pathSnoc_of_gt {t : ℕ} {α : Type*} (w : Fin (t + 1) → α) (y : α)
    (i : Fin (t + 2)) (h : ¬ i.val ≤ t) : pathSnoc w y i = y := by
  simp [pathSnoc, h]

/-- Left and right `k`-edge halves of a `2k`-edge walk viewed from its midpoint `k`. -/
private def leftHalf {k : ℕ} {α : Type*} (φ : Fin (2 * k + 1) → α) : Fin (k + 1) → α :=
  fun i => φ ⟨k - i.val, by omega⟩

private def rightHalf {k : ℕ} {α : Type*} (φ : Fin (2 * k + 1) → α) : Fin (k + 1) → α :=
  fun i => φ ⟨k + i.val, by omega⟩

/-- Glue two `k`-edge walks sharing vertex `0` into a `2k`-edge walk centered at `k`. -/
private def glueMid {k : ℕ} {α : Type*} (w₁ w₂ : Fin (k + 1) → α) : Fin (2 * k + 1) → α :=
  fun i => if _ : i.val ≤ k then w₁ ⟨k - i.val, by omega⟩ else w₂ ⟨i.val - k, by omega⟩

private lemma glueMid_of_le {k : ℕ} {α : Type*} (w₁ w₂ : Fin (k + 1) → α)
    (i : Fin (2 * k + 1)) (h : i.val ≤ k) : glueMid w₁ w₂ i = w₁ ⟨k - i.val, by omega⟩ := by
  simp [glueMid, h]

private lemma glueMid_of_gt {k : ℕ} {α : Type*} (w₁ w₂ : Fin (k + 1) → α)
    (i : Fin (2 * k + 1)) (h : ¬ i.val ≤ k) : glueMid w₁ w₂ i = w₂ ⟨i.val - k, by omega⟩ := by
  simp [glueMid, h]

/-- Lower bound on the stationary probability of an acceptable `t`-edge walk (`1 ≤ t ≤ k`). -/
private lemma acceptable_half_prob_lower (H : Host) (G' R : SimpleGraph H.V)
    [DecidableRel G'.Adj] [DecidableRel R.Adj] (s₀ : Bool) {k : ℕ} {ε : ℝ}
    (hG'le : G' ≤ H.graph) (hG'edges : H.edgeCount / 2 ≤ (G'.edgeFinset.card : ℝ))
    (hG'deg : ∀ u x : H.V, G'.Adj u x →
      ε * H.degR u ≤ ((Finset.univ.filter fun y : H.V =>
        G'.Adj u y ∧ y ≠ x ∧ ¬ R.Adj x y).card : ℝ))
    (hε_pos : 0 < ε) (hkε : 2 * (k : ℝ) ≤ ε * H.b) :
    ∀ (t : ℕ) [DecidablePred (IsAcceptableWalk H G' R s₀ t)], 1 ≤ t → t ≤ k →
      (1 / 2 : ℝ) * (ε / 2) ^ (t - 1) ≤
        famWeight H (pathTree t s₀) ((sideHomFinset H (pathTree t s₀)).filter
          (IsAcceptableWalk H G' R s₀ t)) / treeNorm H (pathTree t s₀) := by
  classical
  suffices ∀ (t : ℕ), 1 ≤ t → t ≤ k →
      (1 / 2 : ℝ) * (ε / 2) ^ (t - 1) ≤
        famWeight H (pathTree t s₀) ((sideHomFinset H (pathTree t s₀)).filter
          (IsAcceptableWalk H G' R s₀ t)) / treeNorm H (pathTree t s₀) by
    intro t _ ht1 htk
    have hfeq : ∀ (inst₁ inst₂ : DecidablePred (IsAcceptableWalk H G' R s₀ t)),
        @Finset.filter _ (IsAcceptableWalk H G' R s₀ t) inst₁ (sideHomFinset H (pathTree t s₀)) =
        @Finset.filter _ (IsAcceptableWalk H G' R s₀ t) inst₂ (sideHomFinset H (pathTree t s₀)) :=
      fun _ _ => Finset.ext fun _ => by simp only [Finset.mem_filter]
    rw [hfeq]
    exact this t ht1 htk
  intro t ht1 htk
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
      let Acc1 := (sideHomFinset H (pathTree 1 s₀)).filter (IsAcceptableWalk H G' R s₀ 1)
      let Vm := Finset.univ.filter fun v : H.V => H.side v = s₀
      let ESet := Vm.sigma fun v => G'.neighborFinset v
      have hESet_card : ESet.card = G'.edgeFinset.card := by
        rw [Finset.card_sigma]
        simp only [SimpleGraph.card_neighborFinset_eq_degree]
        exact sum_degree_bip_side G' H.side (fun u v h => H.bip u v (hG'le h)) s₀
      have hcard_eq : Acc1.card = ESet.card := by
        refine Finset.card_bij (fun φ _ => (⟨φ 0, φ 1⟩ : Σ _ : H.V, H.V)) ?_ ?_ ?_
        · intro φ hφ
          have ⟨hcopy, hG, _⟩ := (Finset.mem_filter.1 hφ).2
          rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset]
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hcopy.1.1 0⟩, hG 0⟩
        · intro φ₁ _ φ₂ _ heq
          have e0 : φ₁ 0 = φ₂ 0 := congrArg Sigma.fst heq
          have e1 : φ₁ 1 = φ₂ 1 := eq_of_heq (Sigma.ext_iff.1 heq).2
          funext i; fin_cases i
          · exact e0
          · exact e1
        · rintro ⟨u, v⟩ huv
          rw [Finset.mem_sigma, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at huv
          obtain ⟨⟨_, hu⟩, hadj⟩ := huv
          let φ : Fin 2 → H.V := fun i => if i = 0 then u else v
          have hside : H.side v = !s₀ := by
            have hne := H.bip u v (hG'le hadj)
            rw [hu] at hne; revert hne; cases s₀ <;> cases H.side v <;> simp
          have hne : u ≠ v := fun h => G'.loopless.irrefl u (h ▸ hadj)
          have hhom : IsSideHom H (pathTree 1 s₀) φ := by
            refine ⟨fun i => ?_, fun a b hab => ?_⟩
            · fin_cases i
              · simpa [φ] using hu
              · simpa [φ, pathTree] using hside
            · fin_cases a <;> fin_cases b
              · simp [pathTree, pathGraph'] at hab
              · simpa [φ] using hG'le hadj
              · simpa [φ] using (hG'le hadj).symm
              · simp [pathTree, pathGraph'] at hab
          have hinj : Function.Injective φ := by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [φ]
          refine ⟨φ, Finset.mem_filter.2 ⟨mem_sideHomFinset.2 hhom,
            ⟨hhom, hinj⟩, fun i => by fin_cases i; simpa [φ] using hadj,
            fun i hi => by omega⟩, by simp [φ]⟩
      have hsum_eq : famWeight H (pathTree 1 s₀) Acc1 / treeNorm H (pathTree 1 s₀) =
          (G'.edgeFinset.card : ℝ) / H.edgeCount := by
        rw [famWeight, Finset.sum_div]
        calc ∑ φ ∈ Acc1, treeWeight H (pathTree 1 s₀) φ / treeNorm H (pathTree 1 s₀)
            = ∑ _φ ∈ Acc1, (1 / H.edgeCount) := by
              refine Finset.sum_congr rfl fun φ hφ => ?_
              rw [pathTree_prob H le_rfl s₀ (mem_sideHomFinset.1 (Finset.mem_filter.1 hφ).1)]
              simp
          _ = (Acc1.card : ℝ) / H.edgeCount := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ = (G'.edgeFinset.card : ℝ) / H.edgeCount := by rw [hcard_eq, hESet_card]
      rw [show (sideHomFinset H (pathTree 1 s₀)).filter (IsAcceptableWalk H G' R s₀ 1) = Acc1 from rfl,
        hsum_eq, le_div_iff₀ H.edgeCount_pos]
      linarith
    | succ r =>
      let t := r + 1
      have hih := ih (by omega) (by omega)
      let Good : (Fin (t + 1) → H.V) → Finset H.V := fun w =>
        Finset.univ.filter fun y =>
          G'.Adj (w (Fin.last t)) y ∧
            y ∉ (Finset.univ : Finset (Fin (t + 1))).image w ∧
            ¬ R.Adj (w ⟨r, by omega⟩) y
      let AccT := (sideHomFinset H (pathTree t s₀)).filter (IsAcceptableWalk H G' R s₀ t)
      let AccT1 := (sideHomFinset H (pathTree (t + 1) s₀)).filter
        (IsAcceptableWalk H G' R s₀ (t + 1))
      have hsnoc_mem : ∀ w ∈ AccT, ∀ y ∈ Good w, pathSnoc w y ∈ AccT1 := by
        intro w hw y hy
        obtain ⟨hcopy, hG, hno⟩ := (Finset.mem_filter.1 hw).2
        obtain ⟨hGy, hynew, hyR⟩ := (Finset.mem_filter.1 hy).2
        have hhom : IsSideHom H (pathTree (t + 1) s₀) (pathSnoc w y) := by
          refine ⟨fun i => ?_, fun a b hab => ?_⟩
          · by_cases hi : i.val ≤ t
            · rw [pathSnoc_of_le w y i hi]; exact hcopy.1.1 ⟨i.val, by omega⟩
            · rw [pathSnoc_of_gt w y i hi]
              have hne := H.bip (w (Fin.last t)) y (hG'le hGy)
              have hwt : H.side (w (Fin.last t)) = if t % 2 = 0 then s₀ else !s₀ :=
                hcopy.1.1 (Fin.last t)
              have hieq : i.val = t + 1 := by omega
              change H.side y = if i.val % 2 = 0 then s₀ else !s₀
              rw [hieq]; rw [hwt] at hne
              revert hne; cases s₀ <;> cases H.side y <;> by_cases hmod : t % 2 = 0 <;>
                simp [hmod, show (t + 1) % 2 = 0 ↔ t % 2 ≠ 0 by omega]
          · have hstep : ∀ x z : Fin (t + 2), x.val + 1 = z.val →
                H.graph.Adj (pathSnoc w y x) (pathSnoc w y z) := by
              intro x z hxz
              by_cases hz : z.val ≤ t
              · rw [pathSnoc_of_le w y x (by omega), pathSnoc_of_le w y z hz]
                exact hcopy.1.2 ⟨x.val, by omega⟩ ⟨z.val, by omega⟩ (Or.inl (by dsimp; omega))
              · rw [pathSnoc_of_le w y x (by omega), pathSnoc_of_gt w y z hz,
                  show (⟨x.val, by omega⟩ : Fin (t + 1)) = Fin.last t from
                    Fin.ext (by dsimp [Fin.last]; omega)]
                exact hG'le hGy
            rcases hab with h1 | h2
            · exact hstep a b h1
            · exact (hstep b a h2).symm
        have hinj : Function.Injective (pathSnoc w y) := by
          intro a b hab
          by_cases ha : a.val ≤ t <;> by_cases hb : b.val ≤ t
          · rw [pathSnoc_of_le w y a ha, pathSnoc_of_le w y b hb] at hab
            have hv := congrArg Fin.val (hcopy.2 hab); exact Fin.ext hv
          · rw [pathSnoc_of_le w y a ha, pathSnoc_of_gt w y b hb] at hab
            exact (hynew (Finset.mem_image.2 ⟨⟨a.val, by omega⟩, Finset.mem_univ _, hab⟩)).elim
          · rw [pathSnoc_of_gt w y a ha, pathSnoc_of_le w y b hb] at hab
            exact (hynew (Finset.mem_image.2 ⟨⟨b.val, by omega⟩, Finset.mem_univ _, hab.symm⟩)).elim
          · exact Fin.ext (by omega)
        refine Finset.mem_filter.2 ⟨mem_sideHomFinset.2 hhom, ⟨hhom, hinj⟩, ?_, ?_⟩
        · intro i
          by_cases hi : i.val + 1 ≤ t
          · rw [pathSnoc_of_le w y i.castSucc (by dsimp; omega),
              pathSnoc_of_le w y i.succ (by dsimp; omega)]
            exact hG ⟨i.val, by omega⟩
          · rw [pathSnoc_of_le w y i.castSucc (by dsimp; omega),
              pathSnoc_of_gt w y i.succ (by dsimp; omega),
              show (⟨i.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (t + 1)) =
                Fin.last t from Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)]
            exact hGy
        · intro i hi
          by_cases hit : i.val + 2 ≤ t
          · rw [pathSnoc_of_le w y i (by omega),
              pathSnoc_of_le w y ⟨i.val + 2, by omega⟩ (by dsimp; omega)]
            exact hno ⟨i.val, by omega⟩ hit
          · rw [pathSnoc_of_le w y i (by omega),
              pathSnoc_of_gt w y ⟨i.val + 2, by omega⟩ (by dsimp; omega),
              show (⟨i.val, by omega⟩ : Fin (t + 1)) = ⟨r, by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hyR
      have hsnoc_prob : ∀ w ∈ AccT, ∀ y ∈ Good w,
          treeWeight H (pathTree (t + 1) s₀) (pathSnoc w y) / treeNorm H (pathTree (t + 1) s₀) =
            (H.degR (w (Fin.last t)))⁻¹ *
              (treeWeight H (pathTree t s₀) w / treeNorm H (pathTree t s₀)) := by
        intro w hw y hy
        rw [pathTree_prob H (by omega) s₀
            (mem_sideHomFinset.1 (Finset.mem_filter.1 (hsnoc_mem w hw y hy)).1),
          pathTree_prob H (by omega) s₀ (mem_sideHomFinset.1 (Finset.mem_filter.1 hw).1)]
        have hprod : ∏ i : Fin (r + 1), (H.degR (pathSnoc w y ⟨i.val + 1, by omega⟩))⁻¹ =
            (∏ i : Fin r, (H.degR (w ⟨i.val + 1, by omega⟩))⁻¹) *
              (H.degR (w (Fin.last t)))⁻¹ := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [pathSnoc_of_le w y _ (by dsimp; omega)]
            rfl
          · rw [pathSnoc_of_le w y _ (by dsimp; omega)]
            rfl
        have hprod' : ∏ i : Fin (t + 1 - 1), (H.degR (pathSnoc w y ⟨i.val + 1, by omega⟩))⁻¹ =
            (∏ i : Fin (t - 1), (H.degR (w ⟨i.val + 1, by omega⟩))⁻¹) *
              (H.degR (w (Fin.last t)))⁻¹ := hprod
        rw [hprod']; ring
      have hGood_card : ∀ w ∈ AccT, (ε / 2) * H.degR (w (Fin.last t)) ≤ ((Good w).card : ℝ) := by
        intro w hw
        have hG := (Finset.mem_filter.1 hw).2.2.1
        have hs : (⟨r, by omega⟩ : Fin t).succ = Fin.last t := Fin.ext (by simp [Fin.val_last, t])
        have hedge0 : G'.Adj (w ⟨r, by omega⟩) (w (Fin.last t)) := by
          rw [← hs]; exact hG ⟨r, by omega⟩
        have hdeg := hG'deg (w (Fin.last t)) (w ⟨r, by omega⟩) hedge0.symm
        let S₁ := Finset.univ.filter fun y : H.V =>
          G'.Adj (w (Fin.last t)) y ∧ y ≠ w ⟨r, by omega⟩ ∧ ¬ R.Adj (w ⟨r, by omega⟩) y
        have hsub : S₁ \ (Finset.univ : Finset (Fin (t + 1))).image w ⊆ Good w := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hy1, hy2⟩
          obtain ⟨ha, _, hnr⟩ := (Finset.mem_filter.1 hy1).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hy2, hnr⟩
        have himg_card : ((Finset.univ : Finset (Fin (t + 1))).image w).card ≤ k :=
          Finset.card_image_le.trans (by simp; omega)
        have hsc : S₁.card ≤ (Good w).card + k := by
          have := Finset.card_sdiff_add_card_inter S₁ ((Finset.univ : Finset (Fin (t + 1))).image w)
          have h1 := Finset.card_le_card hsub
          have h2 : (S₁ ∩ (Finset.univ : Finset (Fin (t + 1))).image w).card ≤ k :=
            (Finset.card_le_card Finset.inter_subset_right).trans himg_card
          omega
        have hscR : (S₁.card : ℝ) ≤ ((Good w).card : ℝ) + (k : ℝ) := by exact_mod_cast hsc
        have hkdeg : 2 * (k : ℝ) ≤ ε * H.degR (w (Fin.last t)) :=
          hkε.trans (mul_le_mul_of_nonneg_left (H.b_le_degR _) hε_pos.le)
        have hdeg' : ε * H.degR (w (Fin.last t)) ≤ (S₁.card : ℝ) := by
          simpa only [Finset.filter_congr_decidable] using hdeg
        linarith
      let Pairs := AccT.sigma Good
      let f : (Σ _ : Fin (t + 1) → H.V, H.V) → Fin (t + 2) → H.V := fun q => pathSnoc q.1 q.2
      have hfinj : Set.InjOn f Pairs := by
        rintro ⟨w₁, y₁⟩ _ ⟨w₂, y₂⟩ _ heq
        have hw : w₁ = w₂ := by
          funext i
          have := congrFun heq i.castSucc
          simpa only [f, pathSnoc_of_le _ _ i.castSucc (by dsimp; omega),
            Fin.val_castSucc, Fin.eta] using this
        have hy : y₁ = y₂ := by
          have := congrFun heq (Fin.last (t + 1))
          simpa only [f, pathSnoc_of_gt _ _ (Fin.last (t + 1)) (by dsimp [Fin.last]; omega)] using this
        exact Sigma.ext hw (by subst hw; exact heq_of_eq hy)
      have hfsub : Pairs.image f ⊆ AccT1 := by
        intro φ hφ
        rcases Finset.mem_image.1 hφ with ⟨⟨w, y⟩, hq, rfl⟩
        exact hsnoc_mem w (Finset.mem_sigma.1 hq).1 y (Finset.mem_sigma.1 hq).2
      let probT1 : (Fin (t + 2) → H.V) → ℝ := fun φ =>
        treeWeight H (pathTree (t + 1) s₀) φ / treeNorm H (pathTree (t + 1) s₀)
      have hle1 : ∑ q ∈ Pairs, treeWeight H (pathTree (t + 1) s₀) (f q) /
            treeNorm H (pathTree (t + 1) s₀) ≤
          famWeight H (pathTree (t + 1) s₀) AccT1 / treeNorm H (pathTree (t + 1) s₀) := by
        rw [famWeight, Finset.sum_div]
        exact (Finset.sum_image (f := probT1) hfinj).symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hfsub fun φ _ _ =>
            div_nonneg (treeWeight_nonneg _ _ _) (treeNorm_pos _ _).le)
      have hpair_lb : (ε / 2) * (famWeight H (pathTree t s₀) AccT / treeNorm H (pathTree t s₀)) ≤
          ∑ q ∈ Pairs, treeWeight H (pathTree (t + 1) s₀) (f q) /
            treeNorm H (pathTree (t + 1) s₀) := by
        rw [Finset.sum_sigma, famWeight, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        rw [Finset.sum_congr rfl (fun y hy => hsnoc_prob w hw y hy),
          Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_
          (div_nonneg (treeWeight_nonneg _ _ _) (treeNorm_pos _ _).le)
        rw [← div_eq_mul_inv, le_div_iff₀ (H.degR_pos _)]
        exact hGood_card w hw
      calc (1 / 2 : ℝ) * (ε / 2) ^ (r + 1 + 1 - 1)
          = (ε / 2) * ((1 / 2 : ℝ) * (ε / 2) ^ (t - 1)) := by
            rw [show r + 1 + 1 - 1 = r + 1 by omega, show t - 1 = r by omega, pow_succ]; ring
        _ ≤ (ε / 2) * (famWeight H (pathTree t s₀) AccT / treeNorm H (pathTree t s₀)) := by
            nlinarith
        _ ≤ famWeight H (pathTree (t + 1) s₀) AccT1 / treeNorm H (pathTree (t + 1) s₀) :=
            hpair_lb.trans hle1

/-- Gluing two `k`-edge homomorphisms sharing vertex `0` gives a `2k`-edge homomorphism. -/
private lemma glueMid_isSideHom {H : Host} {k : ℕ} {w₁ w₂ : Fin (k + 1) → H.V}
    (h1 : IsSideHom H (pathTree k (pathSide false k)) w₁)
    (h2 : IsSideHom H (pathTree k (pathSide false k)) w₂) (h0 : w₁ 0 = w₂ 0) :
    IsSideHom H (pathTree (2 * k) false) (glueMid w₁ w₂) := by
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · by_cases hi : i.val ≤ k
    · rw [glueMid_of_le w₁ w₂ i hi]
      have hs : H.side (w₁ ⟨k - i.val, by omega⟩) = pathSide (pathSide false k) (k - i.val) :=
        h1.1 ⟨k - i.val, by omega⟩
      change H.side (w₁ ⟨k - i.val, by omega⟩) = pathSide false i.val
      rwa [← pathSide_sub false (by omega : k - i.val ≤ k),
        show k - (k - i.val) = i.val by omega] at hs
    · rw [glueMid_of_gt w₁ w₂ i hi]
      have hs : H.side (w₂ ⟨i.val - k, by omega⟩) = pathSide (pathSide false k) (i.val - k) :=
        h2.1 ⟨i.val - k, by omega⟩
      change H.side (w₂ ⟨i.val - k, by omega⟩) = pathSide false i.val
      rwa [pathSide_add, show k + (i.val - k) = i.val by omega] at hs
  · have hstep : ∀ x z : Fin (2 * k + 1), x.val + 1 = z.val →
        H.graph.Adj (glueMid w₁ w₂ x) (glueMid w₁ w₂ z) := by
      intro x z hxz
      by_cases hz : z.val ≤ k
      · rw [glueMid_of_le w₁ w₂ x (by omega), glueMid_of_le w₁ w₂ z hz]
        exact h1.2 ⟨k - x.val, by omega⟩ ⟨k - z.val, by omega⟩ (Or.inr (by dsimp; omega))
      · by_cases hx : x.val ≤ k
        · rw [glueMid_of_le w₁ w₂ x hx, glueMid_of_gt w₁ w₂ z hz,
            show (⟨k - x.val, by omega⟩ : Fin (k + 1)) = 0 from Fin.ext (by dsimp; omega), h0]
          exact h2.2 ⟨0, by omega⟩ ⟨z.val - k, by omega⟩ (Or.inl (by dsimp; omega))
        · rw [glueMid_of_gt w₁ w₂ x hx, glueMid_of_gt w₁ w₂ z hz]
          exact h2.2 ⟨x.val - k, by omega⟩ ⟨z.val - k, by omega⟩ (Or.inl (by dsimp; omega))
    rcases hab with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

/-- Factorization of the stationary walk probability at the midpoint `k`. -/
private lemma glueMid_prob {H : Host} {k : ℕ} (hk : 1 ≤ k) {w₁ w₂ : Fin (k + 1) → H.V}
    (h1 : IsSideHom H (pathTree k (pathSide false k)) w₁)
    (h2 : IsSideHom H (pathTree k (pathSide false k)) w₂) (h0 : w₁ 0 = w₂ 0) :
    treeWeight H (pathTree (2 * k) false) (glueMid w₁ w₂) / treeNorm H (pathTree (2 * k) false) =
      (treeWeight H (pathTree k (pathSide false k)) w₁ / treeNorm H (pathTree k (pathSide false k))) *
      (treeWeight H (pathTree k (pathSide false k)) w₂ / treeNorm H (pathTree k (pathSide false k))) /
      (H.degR (w₁ 0) / H.edgeCount) := by
  have h12 := glueMid_isSideHom h1 h2 h0
  rw [pathTree_prob H (by omega) false h12, pathTree_prob H hk (pathSide false k) h1,
    pathTree_prob H hk (pathSide false k) h2]
  let mid : Fin (2 * k - 1) := ⟨k - 1, by omega⟩
  have hmid_val : glueMid w₁ w₂ ⟨mid.val + 1, by omega⟩ = w₁ 0 := by
    dsimp [glueMid, mid]; split_ifs
    · congr 1; ext; dsimp; omega
    · omega
  have hL_prod : ∏ i ∈ (Finset.univ.erase mid).filter (fun i => i.val < k - 1),
        (H.degR (glueMid w₁ w₂ ⟨i.val + 1, by omega⟩))⁻¹ =
      ∏ j : Fin (k - 1), (H.degR (w₁ ⟨j.val + 1, by omega⟩))⁻¹ := by
    refine Finset.prod_bij (fun i hi => ⟨k - 2 - i.val, by
      have := (Finset.mem_filter.1 hi).2; omega⟩) (by simp) ?_ ?_ ?_
    · intro i₁ h₁ i₂ h₂ heq
      have := (Finset.mem_filter.1 h₁).2
      have := (Finset.mem_filter.1 h₂).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨k - 2 - j.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega,
        Finset.mem_univ _⟩, by dsimp; omega⟩
    · intro i hi
      have hilt := (Finset.mem_filter.1 hi).2
      rw [glueMid_of_le w₁ w₂ _ (by dsimp; omega)]
      congr 3; ext; dsimp; omega
  have hR_prod : ∏ i ∈ (Finset.univ.erase mid).filter (fun i => ¬ i.val < k - 1),
        (H.degR (glueMid w₁ w₂ ⟨i.val + 1, by omega⟩))⁻¹ =
      ∏ j : Fin (k - 1), (H.degR (w₂ ⟨j.val + 1, by omega⟩))⁻¹ := by
    refine Finset.prod_bij (fun i hi => ⟨i.val - k, by
      have hmi : i.val ≠ k - 1 := fun h =>
        Finset.ne_of_mem_erase (Finset.mem_filter.1 hi).1 (Fin.ext h)
      have := (Finset.mem_filter.1 hi).2; omega⟩) (by simp) ?_ ?_ ?_
    · intro i₁ h₁ i₂ h₂ heq
      have hm₁ : i₁.val ≠ k - 1 := fun h =>
        Finset.ne_of_mem_erase (Finset.mem_filter.1 h₁).1 (Fin.ext h)
      have hm₂ : i₂.val ≠ k - 1 := fun h =>
        Finset.ne_of_mem_erase (Finset.mem_filter.1 h₂).1 (Fin.ext h)
      have := (Finset.mem_filter.1 h₁).2
      have := (Finset.mem_filter.1 h₂).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.val + k, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega,
        Finset.mem_univ _⟩, by dsimp; omega⟩
    · intro i hi
      have hmi : i.val ≠ k - 1 := fun h =>
        Finset.ne_of_mem_erase (Finset.mem_filter.1 hi).1 (Fin.ext h)
      have hni := (Finset.mem_filter.1 hi).2
      rw [glueMid_of_gt w₁ w₂ _ (by dsimp; omega)]
      congr 3; ext; dsimp; omega
  have hsplit : ∏ i : Fin (2 * k - 1), (H.degR (glueMid w₁ w₂ ⟨i.val + 1, by omega⟩))⁻¹ =
      (H.degR (w₁ 0))⁻¹ *
        (∏ j : Fin (k - 1), (H.degR (w₁ ⟨j.val + 1, by omega⟩))⁻¹) *
        (∏ j : Fin (k - 1), (H.degR (w₂ ⟨j.val + 1, by omega⟩))⁻¹) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mid), hmid_val,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase mid) (fun i => i.val < k - 1),
      hL_prod, hR_prod, mul_assoc]
  rw [hsplit]
  field_simp [H.edgeCount_ne_zero, (H.degR_pos (w₁ 0)).ne']

/-- In any `Q`-tuple of `k`-edge walks, some pair `i < j` avoids `R`-edges at all equal depths. -/
private lemma ramsey_good_pair {W : Type} (R : SimpleGraph W) {k p Q : ℕ}
    (hk : 1 ≤ k) (hfree : R.CliqueFree p)
    (hRam : ∀ col : Finset (Fin Q) → Fin k, ∃ S : Finset (Fin Q), S.card = p ∧
      ∃ a : Fin k, ∀ e ⊆ S, e.card = 2 → col e = a)
    (f : Fin Q → Fin (k + 1) → W) :
    ∃ i j : Fin Q, i < j ∧ ∀ d : Fin k, ¬ R.Adj (f i d.succ) (f j d.succ) := by
  classical
  by_contra hno
  push Not at hno
  let hasCol : Finset (Fin Q) → Prop := fun e =>
    ∃ d : Fin k, ∀ i ∈ e, ∀ j ∈ e, i ≠ j → R.Adj (f i d.succ) (f j d.succ)
  let col : Finset (Fin Q) → Fin k := fun e =>
    if hc : hasCol e then Classical.choose hc else ⟨0, hk⟩
  obtain ⟨S, hScard, d, hSmono⟩ := hRam col
  have hSadj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R.Adj (f i d.succ) (f j d.succ) := by
    intro i hi j hj hij
    have he_sub : ({i, j} : Finset (Fin Q)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hhc : hasCol {i, j} := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨d', hd'⟩ := hno i j hlt
        refine ⟨d', fun a ha b hb hab => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hd'
        · exact hd'.symm
        · exact (hab rfl).elim
      · obtain ⟨d', hd'⟩ := hno j i hgt
        refine ⟨d', fun a ha b hb hab => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hd'.symm
        · exact hd'
        · exact (hab rfl).elim
    have hspec := Classical.choose_spec hhc
    have hce : Classical.choose hhc = d := by
      have := hSmono {i, j} he_sub (Finset.card_pair hij)
      simpa [col, hhc] using this
    rw [hce] at hspec
    exact hspec i (Finset.mem_insert_self _ _) j
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hij
  have hfinj : Set.InjOn (fun i => f i d.succ) S := by
    intro i hi j hj heq
    dsimp only at heq
    by_contra hij
    exact R.loopless.irrefl _ (heq ▸ hSadj i hi j hj hij)
  refine hfree (S.image fun i => f i d.succ) ⟨?_, by rw [Finset.card_image_of_injOn hfinj, hScard]⟩
  intro x hx y hy hxy
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨j, hj, rfl⟩
  exact hSadj i hi j hj (fun h => hxy (h ▸ rfl))

/-- Per-midpoint fiber bound for joining two `k`-edge halves from `Acc`. -/
private lemma joined_fiber_sq_le (H : Host) (R : SimpleGraph H.V) {k p Q : ℕ}
    (hk : 1 ≤ k) (hfree : R.CliqueFree p)
    (hRam : ∀ col : Finset (Fin Q) → Fin k, ∃ S : Finset (Fin Q), S.card = p ∧
      ∃ a : Fin k, ∀ e ⊆ S, e.card = 2 → col e = a)
    (Acc : Finset (Fin (k + 1) → H.V))
    (hAcc_sub : ∀ w ∈ Acc, IsSideHom H (pathTree k (pathSide false k)) w)
    (Joined : Finset (Fin (2 * k + 1) → H.V))
    (hJmem : ∀ φ, φ ∈ Joined ↔ IsSideHom H (pathTree (2 * k) false) φ ∧
      leftHalf φ ∈ Acc ∧ rightHalf φ ∈ Acc ∧
        ∀ d : Fin k, ¬ R.Adj (leftHalf φ d.succ) (rightHalf φ d.succ))
    (v : H.V) :
    (H.degR v / H.edgeCount) *
        ((∑ w ∈ Acc.filter (fun w => w 0 = v),
            treeWeight H (pathTree k (pathSide false k)) w /
              treeNorm H (pathTree k (pathSide false k))) /
          (H.degR v / H.edgeCount)) ^ 2 ≤
      (Q.choose 2 : ℝ) *
        ∑ φ ∈ Joined.filter (fun φ => φ ⟨k, by omega⟩ = v),
          treeWeight H (pathTree (2 * k) false) φ / treeNorm H (pathTree (2 * k) false) := by
  classical
  let GoodPair : (Fin (k + 1) → H.V) → (Fin (k + 1) → H.V) → Prop :=
    fun w₁ w₂ => ∀ d : Fin k, ¬ R.Adj (w₁ d.succ) (w₂ d.succ)
  let probk : (Fin (k + 1) → H.V) → ℝ := fun w =>
    treeWeight H (pathTree k (pathSide false k)) w / treeNorm H (pathTree k (pathSide false k))
  let prob2k : (Fin (2 * k + 1) → H.V) → ℝ := fun φ =>
    treeWeight H (pathTree (2 * k) false) φ / treeNorm H (pathTree (2 * k) false)
  let pv : ℝ := H.degR v / H.edgeCount
  have hpv_pos : 0 < pv := div_pos (H.degR_pos v) H.edgeCount_pos
  let Sv := Acc.filter fun w => w 0 = v
  have hram_v := weighted_good_pair_ge Sv probk
    (fun w _ => div_nonneg (treeWeight_nonneg _ _ _) (treeNorm_pos _ _).le)
    GoodPair (fun f _ => ramsey_good_pair R hk hfree hRam f)
  have hleft_glue : ∀ w₁ w₂ : Fin (k + 1) → H.V, leftHalf (glueMid w₁ w₂) = w₁ := by
    intro w₁ w₂; funext i; dsimp [leftHalf]; rw [glueMid_of_le w₁ w₂ _ (by dsimp; omega)]
    congr 1; ext; dsimp; omega
  have hright_glue : ∀ {w₁ w₂ : Fin (k + 1) → H.V}, w₁ 0 = w₂ 0 → rightHalf (glueMid w₁ w₂) = w₂ := by
    intro w₁ w₂ h0; funext i; dsimp [rightHalf]; by_cases hi : k + i.val ≤ k
    · rw [glueMid_of_le w₁ w₂ _ (by dsimp; omega),
        show (⟨k - (k + i.val), by omega⟩ : Fin (k + 1)) = 0 from Fin.ext (by simp),
        show i = 0 from Fin.ext (by simp only [Fin.val_zero]; omega), h0]
    · rw [glueMid_of_gt w₁ w₂ _ (by dsimp; omega)]
      congr 1; ext; dsimp; omega
  have hbij : ∑ w₁ ∈ Sv, ∑ w₂ ∈ Sv, (if GoodPair w₁ w₂ then probk w₁ * probk w₂ else 0) =
      pv * ∑ φ ∈ Joined.filter (fun φ => φ ⟨k, by omega⟩ = v), prob2k φ := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun q _ => glueMid q.1 q.2) ?_ ?_ ?_ ?_
    · rintro ⟨w₁, w₂⟩ hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨h1, h2⟩, hgp⟩ := hq
      obtain ⟨hw₁, hv₁⟩ := Finset.mem_filter.1 h1
      obtain ⟨hw₂, hv₂⟩ := Finset.mem_filter.1 h2
      dsimp only at hv₁ hv₂ hgp
      have h0 : w₁ 0 = w₂ 0 := hv₁.trans hv₂.symm
      refine Finset.mem_filter.2 ⟨(hJmem _).2
        ⟨glueMid_isSideHom (hAcc_sub w₁ hw₁) (hAcc_sub w₂ hw₂) h0,
          by rwa [hleft_glue], by rwa [hright_glue h0], by rwa [hleft_glue, hright_glue h0]⟩, ?_⟩
      rw [glueMid_of_le w₁ w₂ _ (by dsimp; omega)]
      simpa [show (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 from Fin.ext (by simp)] using hv₁
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have h0₁ : a₁ 0 = b₁ 0 :=
        (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h₁).1).1).2.trans
          (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h₁).1).2).2.symm
      have h0₂ : a₂ 0 = b₂ 0 :=
        (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h₂).1).1).2.trans
          (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h₂).1).2).2.symm
      exact Prod.ext (by rw [← hleft_glue a₁ b₁, ← hleft_glue a₂ b₂, heq])
        (by rw [← hright_glue h0₁, ← hright_glue h0₂, heq])
    · intro φ hφ
      obtain ⟨hJ, hmid⟩ := Finset.mem_filter.1 hφ
      obtain ⟨_, hL, hR, hgp⟩ := (hJmem φ).1 hJ
      refine ⟨(leftHalf φ, rightHalf φ), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨Finset.mem_filter.2 ⟨hL, by simpa [leftHalf] using hmid⟩,
          Finset.mem_filter.2 ⟨hR, by simpa [rightHalf] using hmid⟩⟩, hgp⟩
      · funext i; by_cases hi : i.val ≤ k
        · rw [glueMid_of_le _ _ i hi]; dsimp [leftHalf]; congr 1; ext; dsimp; omega
        · rw [glueMid_of_gt _ _ i hi]; dsimp [rightHalf]; congr 1; ext; dsimp; omega
    · rintro ⟨w₁, w₂⟩ hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨h1, h2⟩, _⟩ := hq
      obtain ⟨hw₁, hv₁⟩ := Finset.mem_filter.1 h1
      obtain ⟨hw₂, hv₂⟩ := Finset.mem_filter.1 h2
      dsimp only at hv₁ hv₂
      dsimp only [prob2k, probk, pv]
      rw [glueMid_prob hk (hAcc_sub w₁ hw₁) (hAcc_sub w₂ hw₂) (hv₁.trans hv₂.symm), hv₁]
      exact (mul_div_cancel₀ _ hpv_pos.ne').symm
  have hgv_sq : pv * ((∑ w ∈ Sv, probk w) / pv) ^ 2 = (∑ w ∈ Sv, probk w) ^ 2 / pv := by
    field_simp [hpv_pos.ne']
  change pv * ((∑ w ∈ Sv, probk w) / pv) ^ 2 ≤
    (Q.choose 2 : ℝ) * ∑ φ ∈ Joined.filter (fun φ => φ ⟨k, by omega⟩ = v), prob2k φ
  rw [hgv_sq, div_le_iff₀ hpv_pos]
  exact hram_v.trans_eq (by rw [hbij]; ring)

/-- Joining two `k`-edge halves from `Acc` with no `R`-edge at equal positive depth from `k`. -/
private lemma joined_walks_prob_lower (H : Host) (R : SimpleGraph H.V) {k p Q : ℕ}
    (hk : 1 ≤ k) (hQ2 : 2 ≤ Q) (hfree : R.CliqueFree p)
    (hRam : ∀ col : Finset (Fin Q) → Fin k, ∃ S : Finset (Fin Q), S.card = p ∧
      ∃ a : Fin k, ∀ e ⊆ S, e.card = 2 → col e = a)
    (Acc : Finset (Fin (k + 1) → H.V))
    (hAcc_sub : ∀ w ∈ Acc, IsSideHom H (pathTree k (pathSide false k)) w)
    {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hγ : γ ≤ famWeight H (pathTree k (pathSide false k)) Acc /
      treeNorm H (pathTree k (pathSide false k)))
    [DecidablePred fun φ : Fin (2 * k + 1) → H.V =>
      leftHalf φ ∈ Acc ∧ rightHalf φ ∈ Acc ∧
        ∀ d : Fin k, ¬ R.Adj (leftHalf φ d.succ) (rightHalf φ d.succ)] :
    γ ^ 2 / (Q.choose 2 : ℝ) ≤
      famWeight H (pathTree (2 * k) false) ((sideHomFinset H (pathTree (2 * k) false)).filter
        fun φ => leftHalf φ ∈ Acc ∧ rightHalf φ ∈ Acc ∧
          ∀ d : Fin k, ¬ R.Adj (leftHalf φ d.succ) (rightHalf φ d.succ)) /
        treeNorm H (pathTree (2 * k) false) := by
  let T2k := pathTree (2 * k) false
  let Tk := pathTree k (pathSide false k)
  let Joined := (sideHomFinset H (pathTree (2 * k) false)).filter fun φ =>
    leftHalf φ ∈ Acc ∧ rightHalf φ ∈ Acc ∧
      ∀ d : Fin k, ¬ R.Adj (leftHalf φ d.succ) (rightHalf φ d.succ)
  have hJmem : ∀ φ, φ ∈ Joined ↔ IsSideHom H (pathTree (2 * k) false) φ ∧
      leftHalf φ ∈ Acc ∧ rightHalf φ ∈ Acc ∧
        ∀ d : Fin k, ¬ R.Adj (leftHalf φ d.succ) (rightHalf φ d.succ) := fun φ => by
    dsimp only [Joined]; rw [Finset.mem_filter, mem_sideHomFinset]
  let probk : (Fin (k + 1) → H.V) → ℝ := fun w => treeWeight H Tk w / treeNorm H Tk
  let prob2k : (Fin (2 * k + 1) → H.V) → ℝ := fun φ => treeWeight H T2k φ / treeNorm H T2k
  let Vmid : Finset H.V := Finset.univ.filter fun v : H.V => H.side v = pathSide false k
  let pv : H.V → ℝ := fun v => H.degR v / H.edgeCount
  let gv : H.V → ℝ := fun v => (∑ w ∈ Acc.filter (fun w => w 0 = v), probk w) / pv v
  have hpv_pos : ∀ v : H.V, 0 < pv v := fun v => div_pos (H.degR_pos v) H.edgeCount_pos
  have hpv_sum : ∑ v ∈ Vmid, pv v = 1 := by
    simp only [pv, ← Finset.sum_div, Vmid, H.sum_degR_side (pathSide false k),
      div_self H.edgeCount_ne_zero]
  have hmaps_mid : ∀ w ∈ Acc, w 0 ∈ Vmid := fun w hw =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [Tk] using (hAcc_sub w hw).1 0⟩
  have hEg : ∑ v ∈ Vmid, pv v * gv v = ∑ w ∈ Acc, probk w := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_mid probk]
    refine Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ (hpv_pos v).ne'
  have hmaps_J : ∀ φ ∈ Joined, φ ⟨k, by omega⟩ ∈ Vmid := fun φ hφ => by
    simpa [leftHalf] using hmaps_mid (leftHalf φ) ((hJmem φ).1 hφ).2.1
  have hcs := weighted_sq_sum_le Vmid pv gv (fun v _ => (hpv_pos v).le)
  rw [hpv_sum, one_mul, hEg] at hcs
  have hγ' : γ ≤ ∑ w ∈ Acc, probk w := by
    simpa [famWeight, Finset.sum_div, probk] using hγ
  have hsum_v : ∑ v ∈ Vmid, pv v * gv v ^ 2 ≤ (Q.choose 2 : ℝ) * ∑ φ ∈ Joined, prob2k φ := by
    have h1 := Finset.sum_le_sum (s := Vmid) fun v _ =>
      joined_fiber_sq_le H R hk hfree hRam Acc hAcc_sub Joined hJmem v
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps_J prob2k] at h1
    exact h1
  have hQch_pos : (0 : ℝ) < (Q.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hQ2
  rw [div_le_iff₀' hQch_pos, famWeight, Finset.sum_div]
  exact (pow_le_pow_left₀ hγ_nn hγ' 2).trans (hcs.trans hsum_v)

/-- Lower bound on the stationary probability of retained `2k`-edge paths starting on `false`. -/
private lemma retainedPaths_weight_lower (H : Host) {k h p η Q : ℕ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (hQ2 : 2 ≤ Q)
    (hη_str : h * (2 * k) + 2 * k + 1 ≤ η) (hη_rob : 2 * (2 * k) ^ 2 ≤ η)
    (hfree : (linkedGraph H.graph (2 * k) h).CliqueFree p)
    (hRam : ∀ col : Finset (Fin Q) → Fin k, ∃ S : Finset (Fin Q), S.card = p ∧
      ∃ a : Fin k, ∀ e ⊆ S, e.card = 2 → col e = a)
    {ε γ δ : ℝ} (hε : ε = 1 / (16 * ((p - 1 : ℕ) : ℝ)))
    (hγ : γ = (1 / 2 : ℝ) * (ε / 2) ^ (k - 1))
    (hδ : δ = γ ^ 2 / (2 * (Q.choose 2 : ℝ)))
    (hb_deg : 32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ H.b)
    (hb_loss : (((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / δ ≤ H.b) :
    δ * treeNorm H (pathTree (2 * k) false) ≤
      famWeight H (pathTree (2 * k) false) (retainedPaths H η (2 * k) false) := by
  classical
  let R := linkedGraph H.graph (2 * k) h
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hε_pos : 0 < ε := by rw [hε]; positivity
  have hγ_nn : 0 ≤ γ := by rw [hγ]; positivity
  have hQch_pos : (0 : ℝ) < (Q.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hQ2
  have hδ_pos : 0 < δ := by
    rw [hδ]
    have hγ_pos : 0 < γ := by rw [hγ]; positivity
    exact div_pos (pow_pos hγ_pos 2) (by positivity)
  have hεp : 2 * ((p - 1 : ℕ) : ℝ) * ε ≤ 1 / 8 := by
    rw [hε]; field_simp [hp1_pos.ne']; norm_num
  have hb8 : 8 * ((p - 1 : ℕ) : ℝ) ≤ H.b := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hkε : 2 * (k : ℝ) ≤ ε * H.b := by
    rw [hε, one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((p - 1 : ℕ) : ℝ))]
    linarith
  obtain ⟨G', _, hG'le, hG'edges, hG'deg⟩ := exists_pruned_edges H hp R hfree hε_pos hεp hb8
  let Acc := (sideHomFinset H (pathTree k (pathSide false k))).filter
    (IsAcceptableWalk H G' R (pathSide false k) k)
  have hAcck : γ ≤ famWeight H (pathTree k (pathSide false k)) Acc /
      treeNorm H (pathTree k (pathSide false k)) := by
    rw [hγ]; exact acceptable_half_prob_lower H G' R (pathSide false k)
      hG'le hG'edges hG'deg hε_pos hkε k hk le_rfl
  let T2k := pathTree (2 * k) false
  let Joined := (sideHomFinset H T2k).filter fun φ =>
    leftHalf φ ∈ Acc ∧ rightHalf φ ∈ Acc ∧
      ∀ d : Fin k, ¬ R.Adj (leftHalf φ d.succ) (rightHalf φ d.succ)
  have hJoined_lb : 2 * δ ≤ famWeight H T2k Joined / treeNorm H T2k := by
    have hj := joined_walks_prob_lower H R hk hQ2 hfree hRam Acc
      (fun _ hw => mem_sideHomFinset.1 (Finset.mem_filter.1 hw).1) hγ_nn hAcck
    rw [hδ, show 2 * (γ ^ 2 / (2 * (Q.choose 2 : ℝ))) = γ ^ 2 / (Q.choose 2 : ℝ) by ring]
    exact hj
  obtain ⟨B', hB'⟩ := exists_robust_badPaths_all H hη_rob
  let NonSimp := (sideHomFinset H T2k).filter fun φ => ¬ Function.Injective φ
  let BadLoss (j' a : ℕ) : Finset (Fin (2 * k + 1) → H.V) :=
    if ha : a + j' ≤ 2 * k then
      (sideHomFinset H T2k).filter fun φ =>
        subpathMap (2 * k) j' a ha φ ∈ badPaths H η j' (pathSide false a) \ B' j' (pathSide false a)
    else ∅
  let Surv := Joined.filter fun φ =>
    Function.Injective φ ∧
      ∀ j' ∈ Finset.Icc 2 (2 * k), ∀ a ∈ Finset.range (2 * k + 1), φ ∉ BadLoss j' a
  have hdrop_sub : Joined \ Surv ⊆
      NonSimp ∪ (Finset.Icc 2 (2 * k)).biUnion fun j' =>
        (Finset.range (2 * k + 1)).biUnion fun a => BadLoss j' a := by
    intro φ hφ
    obtain ⟨hJ, hns⟩ := Finset.mem_sdiff.1 hφ
    have hhom := (Finset.mem_filter.1 hJ).1
    simp only [Surv, Finset.mem_filter, hJ, true_and] at hns
    push Not at hns
    by_cases hinj : Function.Injective φ
    · obtain ⟨j', hj', a, ha, hbl⟩ := hns hinj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨j', hj', Finset.mem_biUnion.2 ⟨a, ha, hbl⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hhom, hinj⟩)
  have hloss_term : ∀ j' ∈ Finset.Icc 2 (2 * k), ∀ a ∈ Finset.range (2 * k + 1),
      famWeight H T2k (BadLoss j' a) / treeNorm H T2k ≤
        (if a + j' ≤ 2 * k then 2 * ((pathTree j' (pathSide false a)).numExtPairs : ℝ) else 0) *
          (η : ℝ) / H.b := by
    intro j' hj' a _
    obtain ⟨hj'2, hj'L⟩ := Finset.mem_Icc.1 hj'
    by_cases ha : a + j' ≤ 2 * k
    · have hbl : BadLoss j' a = (sideHomFinset H T2k).filter fun φ =>
          subpathMap (2 * k) j' a ha φ ∈
            badPaths H η j' (pathSide false a) \ B' j' (pathSide false a) := by
        simp [BadLoss, ha]
      rw [hbl]
      simp only [ite_eq_left_iff.2 (fun h => absurd ha h)]
      have hproj := famWeight_subpath_le ha false (fun _ h => mem_sideHomFinset.1 h)
        (badPaths H η j' (pathSide false a) \ B' j' (pathSide false a))
      have hbd := (hB' j' (pathSide false a) hj'2 hj'L).2.2
      have hzn := treeNorm_pos H (pathTree j' (pathSide false a))
      calc famWeight H T2k _ / treeNorm H T2k
          ≤ famWeight H (pathTree j' (pathSide false a))
              (badPaths H η j' (pathSide false a) \ B' j' (pathSide false a)) /
              treeNorm H (pathTree j' (pathSide false a)) := hproj
        _ ≤ (2 * ((pathTree j' (pathSide false a)).numExtPairs : ℝ) * (η : ℝ) *
              treeNorm H (pathTree j' (pathSide false a)) / H.b) /
              treeNorm H (pathTree j' (pathSide false a)) :=
            div_le_div_of_nonneg_right hbd hzn.le
        _ = 2 * ((pathTree j' (pathSide false a)).numExtPairs : ℝ) * (η : ℝ) / H.b := by
            field_simp [hzn.ne', H.hb.ne']
    · have hbl : BadLoss j' a = ∅ := by simp [BadLoss, ha]
      rw [hbl]; simp [famWeight, ha]
  have hdrop_lb : famWeight H T2k (Joined \ Surv) / treeNorm H T2k ≤ δ := by
    have hzn := treeNorm_pos H T2k
    have hns_bd : famWeight H T2k NonSimp / treeNorm H T2k ≤ ((2 * k + 1).choose 2 : ℝ) / H.b := by
      have h := famWeight_not_inj_le H T2k
      have hc : Fintype.card T2k.V = 2 * k + 1 := Fintype.card_fin _
      rw [hc] at h
      rwa [div_le_iff₀ hzn]
    have hbl_bd : famWeight H T2k ((Finset.Icc 2 (2 * k)).biUnion fun j' =>
          (Finset.range (2 * k + 1)).biUnion fun a => BadLoss j' a) / treeNorm H T2k ≤
        pathLossFactor (2 * k) * (η : ℝ) / H.b := by
      have h1 : famWeight H T2k ((Finset.Icc 2 (2 * k)).biUnion fun j' =>
            (Finset.range (2 * k + 1)).biUnion fun a => BadLoss j' a) ≤
          ∑ j' ∈ Finset.Icc 2 (2 * k),
            ∑ a ∈ Finset.range (2 * k + 1), famWeight H T2k (BadLoss j' a) :=
        (famWeight_biUnion_le H T2k _ _).trans
          (Finset.sum_le_sum fun _ _ => famWeight_biUnion_le H T2k _ _)
      calc famWeight H T2k _ / treeNorm H T2k
          ≤ (∑ j' ∈ Finset.Icc 2 (2 * k), ∑ a ∈ Finset.range (2 * k + 1),
              famWeight H T2k (BadLoss j' a)) / treeNorm H T2k :=
            div_le_div_of_nonneg_right h1 hzn.le
        _ = ∑ j' ∈ Finset.Icc 2 (2 * k), ∑ a ∈ Finset.range (2 * k + 1),
              famWeight H T2k (BadLoss j' a) / treeNorm H T2k := by simp only [Finset.sum_div]
        _ ≤ ∑ j' ∈ Finset.Icc 2 (2 * k), ∑ a ∈ Finset.range (2 * k + 1),
              (if a + j' ≤ 2 * k then 2 * ((pathTree j' (pathSide false a)).numExtPairs : ℝ) else 0) *
                (η : ℝ) / H.b :=
            Finset.sum_le_sum fun j' hj' => Finset.sum_le_sum fun a ha => hloss_term j' hj' a ha
        _ = pathLossFactor (2 * k) * (η : ℝ) / H.b := by
            simp only [pathLossFactor, Finset.sum_mul, Finset.sum_div]
    have hu := (famWeight_mono hdrop_sub).trans (famWeight_union_le H T2k _ _)
    have hud := div_le_div_of_nonneg_right hu hzn.le
    rw [add_div] at hud
    have hbd : (((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / H.b ≤ δ := by
      rw [div_le_iff₀ H.hb]
      rw [div_le_iff₀ hδ_pos] at hb_loss
      linarith
    rw [add_div] at hbd
    linarith
  have hSurv_sub : Surv ⊆ retainedPaths H η (2 * k) false := by
    intro φ hφ
    by_contra hnr
    simp only [Surv, Finset.mem_filter] at hφ
    obtain ⟨hJ, hinj, hnoBL⟩ := hφ
    obtain ⟨hhom, hLacc, hRacc, hgp⟩ := Finset.mem_filter.1 hJ
    have hcopy : IsCopy H T2k φ := ⟨mem_sideHomFinset.1 hhom, hinj⟩
    obtain ⟨j', a, ha, hj'2, hbad⟩ := not_retained_exists_bad (by omega : 1 ≤ 2 * k) hcopy hnr
    have hj'L : j' ≤ 2 * k := by omega
    have hnot_diff : subpathMap (2 * k) j' a ha φ ∉
        badPaths H η j' (pathSide false a) \ B' j' (pathSide false a) := by
      intro hmem
      apply hnoBL j' (Finset.mem_Icc.2 ⟨hj'2, hj'L⟩) a (Finset.mem_range.2 (by omega))
      simp [BadLoss, ha, hhom]
      exact Finset.mem_sdiff.1 hmem
    have hinB' : subpathMap (2 * k) j' a ha φ ∈ B' j' (pathSide false a) := by
      by_contra hnb; exact hnot_diff (Finset.mem_sdiff.2 ⟨hbad, hnb⟩)
    have hRob := (hB' j' (pathSide false a) hj'2 hj'L).2.1
    by_cases hshort : j' ≤ k + 1
    · have hlink := lem_stretch hRob hj'2 hj'L le_rfl hshort (by omega) hinB' (a := 0) (by omega) hη_str
      simp only [subpathMap, zero_add, mul_one] at hlink
      by_cases h1 : a + 2 ≤ k
      · have hLno := (Finset.mem_filter.1 hLacc).2.2.2 ⟨k - (a + 2), by omega⟩ (by dsimp; omega)
        have hu : leftHalf φ ⟨k - (a + 2), by omega⟩ = φ ⟨a + 2, by omega⟩ := by
          dsimp [leftHalf]; congr 1; ext; dsimp; omega
        have hv : leftHalf φ ⟨k - (a + 2) + 2, by omega⟩ = φ ⟨a, by omega⟩ := by
          dsimp [leftHalf]; congr 1; ext; dsimp; omega
        exact hLno (hu ▸ hv ▸ hlink.symm)
      · by_cases h2 : k ≤ a
        · have hRno := (Finset.mem_filter.1 hRacc).2.2.2 ⟨a - k, by omega⟩ (by dsimp; omega)
          have hu : rightHalf φ ⟨a - k, by omega⟩ = φ ⟨a, by omega⟩ := by
            dsimp [rightHalf]; congr 1; ext; dsimp; omega
          have hv : rightHalf φ ⟨a - k + 2, by omega⟩ = φ ⟨a + 2, by omega⟩ := by
            dsimp [rightHalf]; congr 1; ext; dsimp; omega
          exact hRno (hu ▸ hv ▸ hlink)
        · have hu : leftHalf φ (⟨0, hk⟩ : Fin k).succ = φ ⟨a, by omega⟩ := by
            dsimp [leftHalf]; congr 1; ext; dsimp; omega
          have hv : rightHalf φ (⟨0, hk⟩ : Fin k).succ = φ ⟨a + 2, by omega⟩ := by
            dsimp [rightHalf]; congr 1; ext; dsimp; omega
          exact hgp ⟨0, hk⟩ (hu ▸ hv ▸ hlink)
    · let l := j' - k
      have hlink := lem_stretch hRob hj'2 hj'L (l := l) (by omega) (by omega) (by omega)
        hinB' (a := k - l - a) (by omega) hη_str
      simp only [subpathMap] at hlink
      have hu : leftHalf φ (⟨l - 1, by omega⟩ : Fin k).succ = φ ⟨a + (k - l - a), by omega⟩ := by
        dsimp [leftHalf]; congr 1; ext; dsimp; omega
      have hv : rightHalf φ (⟨l - 1, by omega⟩ : Fin k).succ =
          φ ⟨a + (k - l - a + 2 * l), by omega⟩ := by
        dsimp [rightHalf]; congr 1; ext; dsimp; omega
      exact hgp ⟨l - 1, by omega⟩ (hu ▸ hv ▸ hlink)
  have hSurv_lb : δ ≤ famWeight H T2k Surv / treeNorm H T2k := by
    have hsubJ : Surv ⊆ Joined := fun φ hφ => by simp only [Surv, Finset.mem_filter] at hφ; exact hφ.1
    have hsd := famWeight_sdiff (H := H) (T := T2k) hsubJ
    have hzn := treeNorm_pos H T2k
    have := congrArg (· / treeNorm H T2k) hsd
    rw [sub_div] at this
    linarith
  have hret_lb : δ ≤ famWeight H T2k (retainedPaths H η (2 * k) false) / treeNorm H T2k :=
    hSurv_lb.trans (div_le_div_of_nonneg_right (famWeight_mono hSurv_sub) (treeNorm_pos H T2k).le)
  rwa [le_div_iff₀ (treeNorm_pos H T2k)] at hret_lb

/-- **Theorem 1** (`thm:multi`): for every finite loopless multigraph `F` with at least one edge
and every even `L ≥ 2`, `ex(m, n, F^{(L)}) ≤ C (m^{1/2 + 1/L} √n + n)` for all `1 ≤ m ≤ n`. -/
theorem theorem_multi {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    (F : Multigraph V E) (L : ℕ) (hEven : Even L) (hL : 2 ≤ L) :
    ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (exBipartite m n (subdivision F L) : ℝ) ≤
        C * ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (L : ℝ)) * Real.sqrt n + n) := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 hEven
  have hk : 1 ≤ k := by omega
  let p := Fintype.card V
  have hp : 2 ≤ p := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact Fintype.one_lt_card_iff.2 ⟨F.src e₀, F.dst e₀, F.loopless e₀⟩
  let h := p + Fintype.card E * (2 * k - 1)
  let η := max (h * (2 * k) + 2 * k + 1) (2 * (2 * k) ^ 2)
  have hη_str : h * (2 * k) + 2 * k + 1 ≤ η := le_max_left _ _
  have hη_rob : 2 * (2 * k) ^ 2 ≤ η := le_max_right _ _
  have hη2 : 2 ≤ η := le_trans (by nlinarith : 2 ≤ 2 * (2 * k) ^ 2) hη_rob
  obtain ⟨Q, hRam⟩ := hypergraph_ramsey 2 k p hk
  have hQ2 : 2 ≤ Q := by
    obtain ⟨S, hSc, _⟩ := hRam (fun _ => ⟨0, hk⟩)
    have := hSc ▸ Finset.card_le_univ S
    simpa [Fintype.card_fin] using hp.trans this
  let ε : ℝ := 1 / (16 * ((p - 1 : ℕ) : ℝ))
  let γ : ℝ := (1 / 2 : ℝ) * (ε / 2) ^ (k - 1)
  let δ : ℝ := γ ^ 2 / (2 * (Q.choose 2 : ℝ))
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hQch_pos : (0 : ℝ) < (Q.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hQ2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let d₀ : ℝ := max (32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ))
    ((((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / δ) + 1
  have hd₀_pos : 0 < d₀ := by
    have : 0 ≤ 32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ) := by positivity
    linarith [le_max_left (32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ))
      ((((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / δ)]
  let C₁ : ℝ := threshold η (2 * k) / δ * (2 * (4 : ℝ) ^ (2 * k - 1))
  have hC₁_nn : 0 ≤ C₁ := by
    dsimp [C₁, threshold]; positivity
  let C : ℝ := max (C₁ ^ (1 / ((2 * k : ℕ) : ℝ))) (4 * d₀)
  have hC_nn : 0 ≤ C := le_trans (by linarith : (0 : ℝ) ≤ 4 * d₀) (le_max_right _ _)
  refine ⟨C, fun m n hm hmn => ?_⟩
  classical
  let exSet : Set ℕ := { r : ℕ | ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    IsBipAdj G ∧ IsEmpty ((subdivision F (2 * k)).Copy G) ∧ G.edgeSet.ncard = r }
  have hex_ne : exSet.Nonempty := by
    refine ⟨0, ⊥, fun _ _ h => h.elim, ⟨fun c => ?_⟩, by simp⟩
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hadj : (subdivision F (2 * k)).Adj (.inl (F.src e₀)) (.inr (e₀, ⟨0, by omega⟩)) :=
      Or.inl ⟨rfl, rfl⟩
    exact (c.toHom.map_rel' hadj).elim
  have hex_bdd : BddAbove exSet := by
    refine ⟨(Finset.univ : Finset (Sym2 (Fin m ⊕ Fin n))).card, ?_⟩
    rintro r ⟨G, _, _, rfl⟩
    have hfin : G.edgeSet.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card G.edgeSet hfin]
    exact Finset.card_le_univ _
  obtain ⟨G₀, hbip, hno, hncard⟩ := Nat.sSup_mem hex_ne hex_bdd
  have hex_eq : exBipartite m n (subdivision F (2 * k)) = G₀.edgeFinset.card := by
    rw [exBipartite, ← hncard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hex_eq]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmain_nn : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((2 * k : ℕ) : ℝ)) * Real.sqrt n :=
    mul_nonneg (Real.rpow_nonneg hmR.le _) (Real.sqrt_nonneg _)
  by_cases hE₀ : G₀.edgeFinset.card = 0
  · rw [hE₀, Nat.cast_zero]; exact mul_nonneg hC_nn (add_nonneg hmain_nn hnR.le)
  have hE₀_pos : 0 < G₀.edgeFinset.card := Nat.pos_of_ne_zero hE₀
  obtain ⟨H, ⟨hcopyH⟩, ha_eq, hb_eq, hE_lt, _, hM_card, _⟩ :=
    prune_bipartite hm hmn G₀ hbip hE₀_pos
  let E₀ : ℝ := (G₀.edgeFinset.card : ℝ)
  have hE₀R : 0 < E₀ := Nat.cast_pos.2 hE₀_pos
  by_cases hb_lt : H.b < d₀
  · have hlin : E₀ ≤ 4 * d₀ * (n : ℝ) := by
      have : E₀ / (4 * (n : ℝ)) < d₀ := hb_eq ▸ hb_lt
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    have hC2 : 4 * d₀ ≤ C := le_max_right _ _
    calc E₀ ≤ 4 * d₀ * (n : ℝ) := hlin
      _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC2 hnR.le
      _ ≤ C * ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((2 * k : ℕ) : ℝ)) * Real.sqrt n + (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_nn
  · push Not at hb_lt
    have hnoH : IsEmpty ((subdivision F (2 * k)).Copy H.graph) :=
      ⟨fun c => hno.elim (hcopyH.comp c)⟩
    have hfree : (linkedGraph H.graph (2 * k) h).CliqueFree p :=
      linkedGraph_cliqueFree F hk le_rfl H.graph hnoH
    have hb_deg : 32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ H.b := by
      have := le_max_left (32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ))
        ((((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / δ)
      linarith
    have hb_loss : (((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / δ ≤ H.b := by
      have := le_max_right (32 * (k : ℝ) * ((p - 1 : ℕ) : ℝ))
        ((((2 * k + 1).choose 2 : ℝ) + pathLossFactor (2 * k) * (η : ℝ)) / δ)
      linarith
    have hlb := retainedPaths_weight_lower H hk hp hQ2 hη_str hη_rob hfree hRam
      rfl rfl rfl hb_deg hb_loss
    have hub := famWeight_retainedPaths_le H (η := η) (j := 2 * k) (by omega) hη2 false
    have hps : pathSide false (2 * k) = false := by simp [pathSide]
    rw [hps] at hub
    have hM_R : ((Finset.univ.filter fun v : H.V => H.side v = false).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hM_card
    have hthr_nn : 0 ≤ threshold η (2 * k) := by dsimp [threshold]; positivity
    have hub' : famWeight H (pathTree (2 * k) false) (retainedPaths H η (2 * k) false) ≤
        (m : ℝ) ^ 2 * threshold η (2 * k) := by
      calc _ ≤ _ := hub
        _ ≤ ((m : ℝ) * (m : ℝ)) * threshold η (2 * k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hM_R hM_R (Nat.cast_nonneg _) hmR.le) hthr_nn
        _ = (m : ℝ) ^ 2 * threshold η (2 * k) := by ring
    have hnorm := treeNorm_pathTree_even H k
    have ha_zpow : H.a ^ ((k : ℤ) - 1) = H.a ^ (k - 1) := by
      rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have hb_zpow : H.b ^ (k : ℤ) = H.b ^ k := zpow_natCast H.b k
    rw [ha_zpow, hb_zpow, ha_eq, hb_eq] at hnorm
    have hcomb : E₀ / 2 * (E₀ / (4 * (m : ℝ))) ^ (k - 1) * (E₀ / (4 * (n : ℝ))) ^ k ≤
        threshold η (2 * k) / δ * (m : ℝ) ^ 2 := by
      have h1 : δ * (E₀ / 2 * (E₀ / (4 * (m : ℝ))) ^ (k - 1) * (E₀ / (4 * (n : ℝ))) ^ k) ≤
          (m : ℝ) ^ 2 * threshold η (2 * k) := by
        have h2 : E₀ / 2 * (E₀ / (4 * (m : ℝ))) ^ (k - 1) * (E₀ / (4 * (n : ℝ))) ^ k ≤
            treeNorm H (pathTree (2 * k) false) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_lt.le (by positivity))
            (by positivity)
        exact (mul_le_mul_of_nonneg_left h2 hδ_pos.le).trans (hlb.trans hub')
      have hrhs : threshold η (2 * k) / δ * (m : ℝ) ^ 2 =
          (m : ℝ) ^ 2 * threshold η (2 * k) / δ := by ring
      rw [hrhs, le_div_iff₀' hδ_pos]
      exact h1
    have hpowE : E₀ ^ (2 * k) ≤ C₁ * (m : ℝ) ^ (k + 1) * (n : ℝ) ^ k := by
      rw [div_pow, div_pow, mul_pow, mul_pow] at hcomb
      have hden_pos : 0 < 2 * (4 : ℝ) ^ (2 * k - 1) * (m : ℝ) ^ (k - 1) * (n : ℝ) ^ k := by
        positivity
      have hrew : E₀ / 2 * (E₀ ^ (k - 1) / ((4 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1))) *
            (E₀ ^ k / ((4 : ℝ) ^ k * (n : ℝ) ^ k)) =
          E₀ ^ (2 * k) / (2 * (4 : ℝ) ^ (2 * k - 1) * (m : ℝ) ^ (k - 1) * (n : ℝ) ^ k) := by
        have hEexp : E₀ * E₀ ^ (k - 1) * E₀ ^ k = E₀ ^ (2 * k) := by
          rw [← pow_succ', ← pow_add, show k - 1 + 1 + k = 2 * k by omega]
        have h4exp : (4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ k = (4 : ℝ) ^ (2 * k - 1) := by
          rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]
        field_simp [hEexp, h4exp]
        rw [← hEexp, ← h4exp]; ring
      rw [hrew, div_le_iff₀ hden_pos] at hcomb
      have hmexp : (m : ℝ) ^ 2 * (m : ℝ) ^ (k - 1) = (m : ℝ) ^ (k + 1) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      calc E₀ ^ (2 * k)
          ≤ threshold η (2 * k) / δ * (m : ℝ) ^ 2 *
              (2 * (4 : ℝ) ^ (2 * k - 1) * (m : ℝ) ^ (k - 1) * (n : ℝ) ^ k) := hcomb
        _ = C₁ * ((m : ℝ) ^ 2 * (m : ℝ) ^ (k - 1)) * (n : ℝ) ^ k := by dsimp [C₁]; ring
        _ = C₁ * (m : ℝ) ^ (k + 1) * (n : ℝ) ^ k := by rw [hmexp]
    let X : ℝ := C₁ ^ (1 / ((2 * k : ℕ) : ℝ)) *
      (m : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((2 * k : ℕ) : ℝ)) * Real.sqrt n
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
    have hX_pow : X ^ (2 * k) = C₁ * (m : ℝ) ^ (k + 1) * (n : ℝ) ^ k := by
      dsimp [X]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (C₁ ^ _), ← Real.rpow_mul hC₁_nn,
        one_div_mul_cancel h2k_ne, Real.rpow_one,
        ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hmR.le,
        show ((1 : ℝ) / 2 + 1 / ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) =
            ((k + 1 : ℕ) : ℝ) by push_cast; field_simp [h2k_ne],
        Real.rpow_natCast, pow_mul, Real.sq_sqrt hnR.le]
    have hE_le_X : E₀ ≤ X := le_of_pow_le_pow_left₀ (by omega) hX_nn (hX_pow ▸ hpowE)
    have hC1 : C₁ ^ (1 / ((2 * k : ℕ) : ℝ)) ≤ C := le_max_left _ _
    calc E₀ ≤ X := hE_le_X
      _ ≤ C * ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((2 * k : ℕ) : ℝ)) * Real.sqrt n) := by
          dsimp [X]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hC1 hmain_nn
      _ ≤ C * ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / ((2 * k : ℕ) : ℝ)) * Real.sqrt n + (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_nn

end EvenSubdiv
