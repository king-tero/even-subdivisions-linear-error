import EvenSubdiv.Defs
import EvenSubdiv.Walks
import EvenSubdiv.Paths

/-!
# Diffusion, spider deletions, target spiders, and hypergraph incidence bounds

Formalizes Sections 5–6 and Theorems 2–3 of `certxiv:2612.00174`:
1. Lemma 6 (`lem_diffuse`): stationary walks of length `≥ 2` in a host graph rarely join
   adjacent vertices of a `K_{u,v}`-free auxiliary graph, and the Section 5 corollary
   retaining almost all paths of length `≤ 2k` in any branching walk.
2. Section 6.1 (`spider_deletion_process`): iterative deletion of heavy spider prefixes
   in nondecreasing order of edge count, proving admissibility and extracting robust
   subfamilies `F'_ℓ` with total loss `O(1 / d)`.
3. Lemma 7 (`lem_targets`): constructing `h` pairwise interior-disjoint `s`-spiders of
   uniform leg length `2k` attached to marked vertices of a member of `F'_ℓ`.
4. Theorem 3 (`theorem_inc`) and Theorem 2 (`theorem_simple`): sharp asymmetric extremal
   bounds `O(m^{1/2 + (1 - 1/s)/L} √n + n)` for `L`-subdivisions of incidence graphs of
   `s`-uniform hypergraphs with an apex (when `s`-partite or `L = 2`) and for `K_{s,t}^{(L)}`.
-/

namespace EvenSubdiv

/-! ## Section 1: Elementary convexity, union, and subtree helpers -/

private lemma pow_tangent_le {n : ℕ} {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x) :
    μ ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * μ ^ n * (x - μ) ≤ x ^ (n + 1) := by
  have hdiff : x ^ (n + 1) - μ ^ (n + 1) =
      (x - μ) * ∑ r ∈ Finset.range (n + 1), x ^ r * μ ^ (n - r) := by
    have := geom_sum₂_mul x μ (n + 1)
    rw [mul_comm] at this
    exact this.symm
  have hsum : ∑ r ∈ Finset.range (n + 1), μ ^ n = ((n + 1 : ℕ) : ℝ) * μ ^ n := by
    simp
  have hge : 0 ≤ (x - μ) * ∑ r ∈ Finset.range (n + 1), μ ^ (n - r) * (x ^ r - μ ^ r) := by
    rcases le_total μ x with h | h
    · refine mul_nonneg (sub_nonneg.2 h) (Finset.sum_nonneg fun r _ => ?_)
      exact mul_nonneg (pow_nonneg hμ _) (sub_nonneg.2 (pow_le_pow_left₀ hμ h r))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (Finset.sum_nonpos fun r _ => ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hμ _)
        (sub_nonpos.2 (pow_le_pow_left₀ hx h r))
  have hrew : (x - μ) * ∑ r ∈ Finset.range (n + 1), μ ^ (n - r) * (x ^ r - μ ^ r) =
      x ^ (n + 1) - μ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * μ ^ n * (x - μ) := by
    rw [hdiff]
    have hsplit : ∑ r ∈ Finset.range (n + 1), μ ^ (n - r) * (x ^ r - μ ^ r) =
        (∑ r ∈ Finset.range (n + 1), x ^ r * μ ^ (n - r)) -
          ∑ r ∈ Finset.range (n + 1), μ ^ n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      rw [mul_sub, mul_comm (μ ^ (n - r)) (x ^ r), ← pow_add, Nat.sub_add_cancel hrn]
    rw [hsplit, hsum]; ring
  linarith

private lemma weighted_pow_sum_le {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, 0 ≤ f i) (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ S, w i * f i) ^ m ≤ (∑ i ∈ S, w i) ^ (m - 1) * ∑ i ∈ S, w i * f i ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  set W : ℝ := ∑ i ∈ S, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases hW_nn.eq_or_lt with hW0 | hWpos
  · have hwi : ∀ i ∈ S, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 hW0.symm
    have hlhs : ∑ i ∈ S, w i * f i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hwi i hi]
    have hrhs : ∑ i ∈ S, w i * f i ^ (n + 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hwi i hi]
    rw [hlhs, hrhs, zero_pow (by omega), mul_zero]
  · set μ : ℝ := (∑ i ∈ S, w i * f i) / W
    have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi))
      hWpos.le
    have hpt : ∀ i ∈ S,
        w i * μ ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * μ ^ n * (w i * f i - w i * μ) ≤
          w i * f i ^ (n + 1) := by
      intro i hi
      have h := mul_le_mul_of_nonneg_left (pow_tangent_le (n := n) hμ_nn (hf i hi)) (hw i hi)
      linarith
    have htot := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul] at htot
    have hcancel : (∑ i ∈ S, w i * f i) - W * μ = 0 := by
      dsimp [μ]; field_simp [hWpos.ne']; ring
    rw [hcancel, mul_zero, add_zero] at htot
    have hmul := mul_le_mul_of_nonneg_left htot (pow_nonneg hWpos.le n)
    have hWμ : W * μ = ∑ i ∈ S, w i * f i := mul_div_cancel₀ _ hWpos.ne'
    calc (∑ i ∈ S, w i * f i) ^ (n + 1)
        = (W * μ) ^ (n + 1) := by rw [hWμ]
      _ = W ^ n * (W * μ ^ (n + 1)) := by ring
      _ ≤ W ^ n * ∑ i ∈ S, w i * f i ^ (n + 1) := hmul

private lemma prob_pow_sum_le {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1)
    (hf : ∀ i ∈ S, 0 ≤ f i) (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ S, w i * f i) ^ m ≤ ∑ i ∈ S, w i * f i ^ m := by
  simpa [hw1] using weighted_pow_sum_le S w f hw hf m hm

private lemma famWeight_union_le' (H : Host) (T : BipTree) (A B : Finset (T.V → H.V)) :
    famWeight H T (A ∪ B) ≤ famWeight H T A + famWeight H T B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := treeWeight H T)
  have hnn : 0 ≤ ∑ φ ∈ A ∩ B, treeWeight H T φ := famWeight_nonneg H T (A ∩ B)
  dsimp only [famWeight] at *; linarith

private lemma famWeight_biUnion_le' {ι : Type*} (H : Host) (T : BipTree)
    (s : Finset ι) (f : ι → Finset (T.V → H.V)) :
    famWeight H T (s.biUnion f) ≤ ∑ i ∈ s, famWeight H T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [famWeight]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (famWeight_union_le' H T _ _).trans (add_le_add le_rfl ih)

private lemma isLight_mono {H : Host} {T : BipTree} {η : ℕ}
    {F₁ F₂ : Finset (T.V → H.V)} (h : F₁ ⊆ F₂) {y : T.Leaf → H.V}
    (hy : IsLight H T η F₂ y) : IsLight H T η F₁ y := by
  refine lt_of_le_of_lt ?_ hy
  exact famWeight_mono (Finset.filter_subset_filter _ h)

private lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    omega

private lemma isSimplePath_side {H : Host} {L : ℕ} {u v : H.V} {p : Fin (L + 1) → H.V}
    (hp : IsSimplePath H.graph L u v p) {s₀ : Bool} (hs₀ : H.side u = s₀) :
    ∀ t : Fin (L + 1), H.side (p t) = pathSide s₀ t.val := by
  rintro ⟨t, ht⟩
  induction t with
  | zero =>
    simpa [pathSide, hp.2.1] using hs₀
  | succ t ih =>
    have hadj : H.graph.Adj (p ⟨t, by omega⟩) (p ⟨t + 1, ht⟩) := hp.2.2.2 ⟨t, by omega⟩
    have hbip := H.bip _ _ hadj
    rw [ih (by omega)] at hbip
    dsimp [pathSide] at hbip ⊢
    cases s₀ <;> cases h : H.side (p ⟨t + 1, ht⟩) <;> split_ifs at hbip ⊢ <;> simp_all <;> omega

/-- Transporting a bipartite tree across an injective induced side-preserving map. -/
private lemma isSubtree_image {T₁ T₂ : BipTree} (f : T₁.V → T₂.V)
    (_hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, T₂.graph.Adj (f u) (f v) ↔ T₁.graph.Adj u v) :
    T₂.IsSubtree (Finset.univ.image f) := by
  have : Nonempty ↑(Finset.univ.image f) := by
    obtain ⟨u₀⟩ := T₁.nonempty
    exact ⟨⟨f u₀, Finset.mem_image_of_mem f (Finset.mem_univ u₀)⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, _, hu⟩ := Finset.mem_image.1 x.2
  obtain ⟨v, _, hv⟩ := Finset.mem_image.1 y.2
  obtain ⟨w⟩ := T₁.isTree.connected u v
  let lift : T₁.V → ↑(Finset.univ.image f) :=
    fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  have hwalk : ∀ {a b : T₁.V}, T₁.graph.Walk a b →
      (T₂.graph.induce (Finset.univ.image f : Set T₂.V)).Reachable (lift a) (lift b) := by
    intro a b q
    induction q with
    | nil => exact .refl _
    | cons hadj _ ih =>
      exact (show (T₂.graph.induce (Finset.univ.image f : Set T₂.V)).Adj (lift _) (lift _) from
        (hf_adj _ _).2 hadj).reachable.trans ih
  have hx : lift u = x := Subtype.ext hu
  have hy : lift v = y := Subtype.ext hv
  exact hx ▸ hy ▸ hwalk w

/-- Isomorphism between `T₁` and the induced image of an induced side-preserving embedding. -/
private noncomputable def isoImage {T₁ T₂ : BipTree} (f : T₁.V → T₂.V)
    (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, T₂.graph.Adj (f u) (f v) ↔ T₁.graph.Adj u v)
    (hf_side : ∀ u, T₂.side (f u) = T₁.side u) :
    T₁.Iso (T₂.sub (Finset.univ.image f) (isSubtree_image f hf_inj hf_adj)) where
  toIso :=
    { toEquiv := Equiv.ofBijective
        (fun u => ⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u)⟩)
        ⟨fun _ _ h => hf_inj (congrArg Subtype.val h), fun y => by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.1 y.2
          exact ⟨u, Subtype.ext hu⟩⟩
      map_rel_iff' := fun {u v} => hf_adj u v }
  map_side := hf_side

private lemma isoImage_apply {T₁ T₂ : BipTree} (f : T₁.V → T₂.V)
    (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, T₂.graph.Adj (f u) (f v) ↔ T₁.graph.Adj u v)
    (hf_side : ∀ u, T₂.side (f u) = T₁.side u) (u : T₁.V) :
    ((isoImage f hf_inj hf_adj hf_side).toIso u).1 = f u := rfl

private lemma branch_eq_of_closed {T : BipTree} {u w : T.V} (huw : T.graph.Adj u w)
    {B : Finset T.V} (hu : u ∈ B) (hw : w ∈ B)
    (hreach : ∀ x ∈ B, (hx : x ≠ u) →
      (T.graph.induce ({u}ᶜ : Set T.V)).Reachable ⟨x, hx⟩ ⟨w, huw.ne'⟩)
    (hclosed : ∀ x ∈ B, x ≠ u → ∀ y, T.graph.Adj x y → y ∈ B) :
    T.branch u w = B := by
  ext x
  rw [T.mem_branch]
  constructor
  · rintro (rfl | ⟨hx, _, ⟨q⟩⟩)
    · exact hu
    · have hwalk : ∀ {a b : ({u}ᶜ : Set T.V)},
          (T.graph.induce ({u}ᶜ : Set T.V)).Walk a b → a.1 ∈ B → b.1 ∈ B := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons c d _ hcd _ ih => intro hc; exact ih (hclosed c.1 hc c.2 d.1 hcd)
      exact hwalk q.reverse hw
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · exact Or.inr ⟨hxu, huw.ne', hreach x hx hxu⟩

private lemma famWeight_not_inj_of_filter_le (H : Host) (T : BipTree) :
    famWeight H T ((sideHomFinset H T).filter fun φ => ¬ Function.Injective φ) / treeNorm H T ≤
      ((Fintype.card T.V).choose 2 : ℝ) / H.b := by
  rw [div_le_iff₀ (treeNorm_pos H T)]
  exact famWeight_not_inj_le H T

/-! ## Section 2: Lemma 6 (`lem_diffuse`) and the Section 5 corollary -/

private lemma prod_prob_collision_le {V : Type*} [Fintype V] [DecidableEq V]
    {u : ℕ} (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x : V, p x = 1)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : ∀ x, p x ≤ δ) {i₁ i₂ : Fin u} (hne : i₁ ≠ i₂) :
    ∑ f : Fin u → V, (if f i₁ = f i₂ then ∏ i : Fin u, p (f i) else 0) ≤ δ := by
  let S : Finset (Fin u → V) := Finset.univ.filter fun f => f i₁ = f i₂
  let rest : (Fin u → V) → ({i : Fin u // i ≠ i₂} → V) := fun f i => f i.1
  have hrest_inj : Set.InjOn rest (S : Set (Fin u → V)) := by
    intro f hf g hg hfg
    have hf' : f i₁ = f i₂ := (Finset.mem_filter.1 hf).2
    have hg' : g i₁ = g i₂ := (Finset.mem_filter.1 hg).2
    funext i
    by_cases hi : i = i₂
    · subst hi; rw [← hf', ← hg']
      exact congrFun hfg ⟨i₁, hne⟩
    · exact congrFun hfg ⟨i, hi⟩
  rw [← Finset.sum_filter]
  have h1 : ∑ f ∈ S, ∏ i : Fin u, p (f i) ≤
      ∑ f ∈ S, δ * ∏ i : {i : Fin u // i ≠ i₂}, p (rest f i) := by
    refine Finset.sum_le_sum fun f _ => ?_
    have hsplit : ∏ i : Fin u, p (f i) =
        p (f i₂) * ∏ i ∈ Finset.univ.erase i₂, p (f i) :=
      (Finset.mul_prod_erase Finset.univ (fun i => p (f i)) (Finset.mem_univ i₂)).symm
    have hprod_sub : ∏ i ∈ Finset.univ.erase i₂, p (f i) =
        ∏ i : {i : Fin u // i ≠ i₂}, p (rest f i) := by
      refine (Finset.prod_nbij (fun i : {i : Fin u // i ≠ i₂} => i.1)
        (fun i _ => Finset.mem_erase.2 ⟨i.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.1 hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsplit, hprod_sub]
    exact mul_le_mul_of_nonneg_right (hδ (f i₂)) (Finset.prod_nonneg fun _ _ => hp _)
  have h2 : ∑ f ∈ S, δ * ∏ i : {i : Fin u // i ≠ i₂}, p (rest f i) =
      ∑ g ∈ S.image rest, δ * ∏ i : {i : Fin u // i ≠ i₂}, p (g i) :=
    (Finset.sum_image (f := fun g : {i : Fin u // i ≠ i₂} → V => δ * ∏ i, p (g i))
      (fun f hf g hg hfg => hrest_inj hf hg hfg)).symm
  have h3 : ∑ g ∈ S.image rest, δ * ∏ i : {i : Fin u // i ≠ i₂}, p (g i) ≤
      ∑ g : {i : Fin u // i ≠ i₂} → V, δ * ∏ i : {i : Fin u // i ≠ i₂}, p (g i) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg hδ_nn (Finset.prod_nonneg fun _ _ => hp _)
  have h4 : ∑ g : {i : Fin u // i ≠ i₂} → V, δ * ∏ i : {i : Fin u // i ≠ i₂}, p (g i) = δ := by
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
    simp [hp1]
  linarith

private lemma bip_free_prob_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj]
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hfree : ∀ A B : Finset V, A.card = u → B.card = v → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ R.Adj x y)
    (p q : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x : V, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y : V, q y = 1)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hpδ : ∀ x, p x ≤ δ) (hqδ : ∀ y, q y ≤ δ) :
    (∑ x : V, ∑ y : V, if R.Adj x y then p x * q y else 0) ^ (u * v) ≤
      ((u + v).choose 2 : ℝ) * δ := by
  let P : (Fin u → V) → ℝ := fun f => ∏ i : Fin u, p (f i)
  let Q : (Fin v → V) → ℝ := fun g => ∏ j : Fin v, q (g j)
  have hP_nn : ∀ f, 0 ≤ P f := fun f => Finset.prod_nonneg fun _ _ => hp _
  have hQ_nn : ∀ g, 0 ≤ Q g := fun g => Finset.prod_nonneg fun _ _ => hq _
  have hP1 : ∑ f : Fin u → V, P f = 1 := by
    dsimp [P]; rw [← Fintype.prod_sum]; simp [hp1]
  have hQ1 : ∑ g : Fin v → V, Q g = 1 := by
    dsimp [Q]; rw [← Fintype.prod_sum]; simp [hq1]
  let c : ℝ := ∑ x : V, ∑ y : V, if R.Adj x y then p x * q y else 0
  let M : (Fin u → V) → ℝ := fun f => ∑ y : V, if (∀ i : Fin u, R.Adj (f i) y) then q y else 0
  have hM_nn : ∀ f, 0 ≤ M f := fun f => Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hq y; exact le_rfl]
  have hc_rew : c = ∑ y : V, q y * ∑ x : V, if R.Adj x y then p x else 0 := by
    dsimp [c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hM_avg : ∑ f : Fin u → V, P f * M f =
      ∑ y : V, q y * (∑ x : V, if R.Adj x y then p x else 0) ^ u := by
    have h1 : ∑ f : Fin u → V, P f * M f =
        ∑ y : V, q y * ∑ f : Fin u → V, if (∀ i : Fin u, R.Adj (f i) y) then P f else 0 := by
      simp_rw [M, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [show (∑ x : V, if R.Adj x y then p x else 0) ^ u =
        ∏ _i : Fin u, ∑ x : V, if R.Adj x y then p x else 0 by simp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp [P]
    by_cases hall : ∀ i : Fin u, R.Adj (f i) y
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  have hstep1 : c ^ u ≤ ∑ f : Fin u → V, P f * M f := by
    rw [hc_rew, hM_avg]
    exact prob_pow_sum_le Finset.univ q (fun y => ∑ x : V, if R.Adj x y then p x else 0)
      (fun y _ => hq y) hq1
      (fun y _ => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hp x; exact le_rfl]) u hu
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact mul_nonneg (hp _) (hq _); exact le_rfl]
  have hstep2 : c ^ (u * v) ≤ ∑ f : Fin u → V, P f * M f ^ v := by
    rw [pow_mul]
    calc (c ^ u) ^ v ≤ (∑ f : Fin u → V, P f * M f) ^ v := pow_le_pow_left₀ (pow_nonneg hc_nn u) hstep1 v
      _ ≤ ∑ f : Fin u → V, P f * M f ^ v :=
          prob_pow_sum_le Finset.univ P M (fun f _ => hP_nn f) hP1 (fun f _ => hM_nn f) v hv
  have hM_pow : ∀ f : Fin u → V, M f ^ v =
      ∑ g : Fin v → V, if (∀ (i : Fin u) (j : Fin v), R.Adj (f i) (g j)) then Q g else 0 := by
    intro f
    rw [show M f ^ v = ∏ _j : Fin v, M f by simp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp [Q]
    by_cases hall : ∀ (i : Fin u) (j : Fin v), R.Adj (f i) (g j)
    · have : ∀ j : Fin v, ∀ i : Fin u, R.Adj (f i) (g j) := fun j i => hall i j
      rw [ite_eq_left_iff.2 (fun h => (h hall).elim)]
      exact Finset.prod_congr rfl fun j _ => ite_eq_left_iff.2 (fun h => (h (this j)).elim)
    · rw [ite_eq_right_iff.2 (fun h => (hall h).elim)]
      push Not at hall
      obtain ⟨i₀, j₀, hij₀⟩ := hall
      have hj₀ : ¬ ∀ i : Fin u, R.Adj (f i) (g j₀) := fun h => hij₀ (h i₀)
      exact Finset.prod_eq_zero
        (f := fun j => if ∀ i : Fin u, R.Adj (f i) (g j) then q (g j) else 0)
        (Finset.mem_univ j₀) (ite_eq_right_iff.2 fun h => (hj₀ h).elim)
  let pairsU := (Finset.univ : Finset (Fin u × Fin u)).filter fun e => e.1 < e.2
  let pairsV := (Finset.univ : Finset (Fin v × Fin v)).filter fun e => e.1 < e.2
  have hpt_le : ∀ (f : Fin u → V) (g : Fin v → V),
      (if (∀ i j, R.Adj (f i) (g j)) then P f * Q g else 0) ≤
        (∑ e ∈ pairsU, if f e.1 = f e.2 then P f * Q g else 0) +
        (∑ e ∈ pairsV, if g e.1 = g e.2 then P f * Q g else 0) := by
    intro f g
    have hnn : 0 ≤ P f * Q g := mul_nonneg (hP_nn f) (hQ_nn g)
    have hU_nn : 0 ≤ ∑ e ∈ pairsU, if f e.1 = f e.2 then P f * Q g else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
    have hV_nn : 0 ≤ ∑ e ∈ pairsV, if g e.1 = g e.2 then P f * Q g else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
    by_cases hall : ∀ i j, R.Adj (f i) (g j)
    · rw [ite_eq_left_iff.2 (fun h => (h hall).elim)]
      have hnotboth : ¬ (Function.Injective f ∧ Function.Injective g) := by
        rintro ⟨hf_inj, hg_inj⟩
        have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hy
          exact R.ne_of_adj (hall i j) hj.symm
        obtain ⟨x, hx, y, hy, hna⟩ := hfree (Finset.univ.image f) (Finset.univ.image g)
          (by rw [Finset.card_image_of_injective _ hf_inj]; simp)
          (by rw [Finset.card_image_of_injective _ hg_inj]; simp) hdisj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
        exact hna (hall i j)
      have hcase : (∃ e ∈ pairsU, f e.1 = f e.2) ∨ (∃ e ∈ pairsV, g e.1 = g e.2) := by
        by_cases hfi : Function.Injective f
        · right
          have hgi : ¬ Function.Injective g := fun hg => hnotboth ⟨hfi, hg⟩
          unfold Function.Injective at hgi; push Not at hgi
          obtain ⟨j₁, j₂, heq, hne⟩ := hgi
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact ⟨(j₁, j₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, heq⟩
          · exact ⟨(j₂, j₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, heq.symm⟩
        · left
          unfold Function.Injective at hfi; push Not at hfi
          obtain ⟨i₁, i₂, heq, hne⟩ := hfi
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact ⟨(i₁, i₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, heq⟩
          · exact ⟨(i₂, i₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, heq.symm⟩
      rcases hcase with ⟨e₀, he₀, hfe⟩ | ⟨e₀, he₀, hge⟩
      · have h1 := Finset.single_le_sum (f := fun e : Fin u × Fin u =>
            if f e.1 = f e.2 then P f * Q g else 0)
            (fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]) he₀
        rw [ite_eq_left_iff.2 (fun h => (h hfe).elim)] at h1
        exact le_add_of_le_of_nonneg h1 hV_nn
      · have h2 := Finset.single_le_sum (f := fun e : Fin v × Fin v =>
            if g e.1 = g e.2 then P f * Q g else 0)
            (fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]) he₀
        rw [ite_eq_left_iff.2 (fun h => (h hge).elim)] at h2
        exact le_add_of_nonneg_of_le hU_nn h2
    · simp only [hall, ↓reduceIte]
      exact add_nonneg hU_nn hV_nn
  have hsum_fg : ∑ f : Fin u → V, P f * M f ^ v ≤
      (pairsU.card : ℝ) * δ + (pairsV.card : ℝ) * δ := by
    have hrew : ∑ f : Fin u → V, P f * M f ^ v =
        ∑ f : Fin u → V, ∑ g : Fin v → V, if (∀ i j, R.Adj (f i) (g j)) then P f * Q g else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hM_pow f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
    rw [hrew]
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin u → V))) fun f _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin v → V))) fun g _ => hpt_le f g
    simp_rw [Finset.sum_add_distrib] at hle
    have hU : ∑ f : Fin u → V, ∑ g : Fin v → V, ∑ e ∈ pairsU,
        (if f e.1 = f e.2 then P f * Q g else 0) ≤ (pairsU.card : ℝ) * δ := by
      trans ∑ e ∈ pairsU, ∑ f : Fin u → V, (if f e.1 = f e.2 then P f else 0)
      · rw [Finset.sum_comm]
        have : ∀ f : Fin u → V, ∑ g : Fin v → V, ∑ e ∈ pairsU,
            (if f e.1 = f e.2 then P f * Q g else 0) =
            ∑ e ∈ pairsU, if f e.1 = f e.2 then P f else 0 := by
          intro f; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hfe : f e.1 = f e.2 <;> simp [hfe, ← Finset.mul_sum, hQ1]
        rw [Finset.sum_comm]
        simp_rw [this]; exact Finset.sum_comm.le
      · rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun e he =>
          prod_prob_collision_le p hp hp1 hδ_nn hpδ (Finset.mem_filter.1 he).2.ne
    have hV : ∑ f : Fin u → V, ∑ g : Fin v → V, ∑ e ∈ pairsV,
        (if g e.1 = g e.2 then P f * Q g else 0) ≤ (pairsV.card : ℝ) * δ := by
      trans ∑ e ∈ pairsV, ∑ g : Fin v → V, (if g e.1 = g e.2 then Q g else 0)
      · rw [Finset.sum_comm]
        have : ∀ g : Fin v → V, ∑ f : Fin u → V, ∑ e ∈ pairsV,
            (if g e.1 = g e.2 then P f * Q g else 0) =
            ∑ e ∈ pairsV, if g e.1 = g e.2 then Q g else 0 := by
          intro g; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hge : g e.1 = g e.2 <;> simp [hge, ← Finset.sum_mul, hP1]
        simp_rw [this]; exact Finset.sum_comm.le
      · rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun e he =>
          prod_prob_collision_le q hq hq1 hδ_nn hqδ (Finset.mem_filter.1 he).2.ne
    linarith
  have hcard_pairs : ∀ m : ℕ, ((Finset.univ : Finset (Fin m × Fin m)).filter fun e => e.1 < e.2).card ≤
      m.choose 2 := by
    intro m
    calc ((Finset.univ : Finset (Fin m × Fin m)).filter fun e => e.1 < e.2).card
        ≤ ((Finset.univ : Finset (Fin m)).powersetCard 2).card :=
          Finset.card_le_card_of_injOn (fun e : Fin m × Fin m => ({e.1, e.2} : Finset (Fin m)))
            (fun e he => Finset.mem_powersetCard.2
              ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.1 he).2.ne⟩)
            (fun e₁ he₁ e₂ he₂ heq => by
              rcases e₁ with ⟨a₁, b₁⟩; rcases e₂ with ⟨a₂, b₂⟩
              have h1 : a₁ < b₁ := (Finset.mem_filter.1 he₁).2
              have h2 : a₂ < b₂ := (Finset.mem_filter.1 he₂).2
              rw [Finset.Subset.antisymm_iff] at heq
              have ha : a₁ = a₂ ∨ a₁ = b₂ := by simpa using heq.1 (Finset.mem_insert_self _ _)
              have hb : b₁ = a₂ ∨ b₁ = b₂ := by
                simpa using heq.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (h1.ne rfl).elim
              · rfl
              · exact (lt_asymm h1 h2).elim
              · exact (h1.ne rfl).elim)
      _ = m.choose 2 := by simp [Finset.card_powersetCard]
  have hch_nat : u.choose 2 + v.choose 2 ≤ (u + v).choose 2 := by
    rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
    obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu
    obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' hv
    have hmul : (u' + 1) * u' + (v' + 1) * v' ≤ (u' + 1 + (v' + 1)) * (u' + v' + 1) := by nlinarith
    have e1 := Nat.even_mul_pred_self (u' + 1)
    have e2 := Nat.even_mul_pred_self (v' + 1)
    obtain ⟨a, ha⟩ := e1; obtain ⟨b, hb⟩ := e2
    simp only [Nat.add_sub_cancel] at ha hb ⊢
    rw [show u' + 1 + (v' + 1) - 1 = u' + v' + 1 by omega]
    omega
  have hch_R : (pairsU.card : ℝ) + (pairsV.card : ℝ) ≤ ((u + v).choose 2 : ℝ) := by
    exact_mod_cast (Nat.add_le_add (hcard_pairs u) (hcard_pairs v)).trans hch_nat
  calc c ^ (u * v) ≤ ∑ f : Fin u → V, P f * M f ^ v := hstep2
    _ ≤ ((pairsU.card : ℝ) + (pairsV.card : ℝ)) * δ := by linarith
    _ ≤ ((u + v).choose 2 : ℝ) * δ := mul_le_mul_of_nonneg_right hch_R hδ_nn

private lemma pathTree_prob_eq (H : Host) {j : ℕ} (hj : 1 ≤ j) (s₀ : Bool)
    {φ : Fin (j + 1) → H.V} (hφ : IsSideHom H (pathTree j s₀) φ) :
    treeWeight H (pathTree j s₀) φ / treeNorm H (pathTree j s₀) =
      (1 / H.edgeCount) * ∏ i : Fin (j - 1), (H.degR (φ ⟨i.val + 1, by omega⟩))⁻¹ := by
  rw [treeWeight_div_norm H (pathTree j s₀) hφ]
  congr 1
  have hsplit : ∏ u : Fin (j + 1), H.degR (φ u) ^ (1 - ((pathTree j s₀).graph.degree u : ℤ)) =
      ∏ u ∈ Finset.univ.filter (fun u : Fin (j + 1) => 0 < u.val ∧ u.val < j),
        (H.degR (φ u))⁻¹ := by
    rw [← Finset.prod_filter_of_ne (p := fun u : Fin (j + 1) => 0 < u.val ∧ u.val < j)]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have h := (Finset.mem_filter.1 hu).2
      rw [pathTree_degree, ite_eq_left_iff.2 (fun hn => (hn h.1).elim),
        ite_eq_left_iff.2 (fun hn => (hn h.2).elim)]; norm_num
    · intro u _ hne
      have hd := pathTree_degree j s₀ u
      by_contra hnot
      push Not at hnot
      have h1 : (pathTree j s₀).graph.degree u = 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le u.val) with h0 | h0
        · rw [hd, ← h0]; simp [show 0 < j by omega]
        · have : u.val = j := by have := u.isLt; omega
          rw [hd, this]; simp [show 0 < j by omega]
      rw [h1] at hne; simp at hne
  rw [hsplit]
  refine (Finset.prod_bij (fun (i : Fin (j - 1)) _ => (⟨i.val + 1, by omega⟩ : Fin (j + 1)))
    (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos _, by have := i.isLt; exact show i.val + 1 < j by omega⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun u hu => by
      have h := (Finset.mem_filter.1 hu).2
      exact ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ => rfl)).symm

/-- **Lemma 6** (`lem:diffuse`): if a simple graph `R` on `H.V` contains no `K_{u, v}`
(with `u, v ≥ 1`), then the probability `c` that the endpoints of a stationary `j`-edge walk
(`j ≥ 2`) are `R`-adjacent satisfies `c ^ (u * v) ≤ (u + v).choose 2 / H.b`. -/
theorem lem_diffuse (H : Host) (R : SimpleGraph H.V) [DecidableRel R.Adj]
    {u v j : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hj : 2 ≤ j) (s₀ : Bool)
    (hfree : ∀ A B : Finset H.V, A.card = u → B.card = v → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ R.Adj x y) :
    (famWeight H (pathTree j s₀)
        ((sideHomFinset H (pathTree j s₀)).filter fun φ => R.Adj (φ 0) (φ (Fin.last j))) /
      treeNorm H (pathTree j s₀)) ^ (u * v) ≤
      ((u + v).choose 2 : ℝ) / H.b := by
  classical
  let Tj := pathTree j s₀
  let T1 := pathTree (j - 1) (!s₀)
  let pi : H.V → ℝ := fun w => if H.side w = !s₀ then H.degR w / H.edgeCount else 0
  have hpi_nn : ∀ w, 0 ≤ pi w := fun w => by
    dsimp [pi]; split_ifs <;> [exact div_nonneg (H.degR_pos w).le H.edgeCount_pos.le; exact le_rfl]
  have hpi1 : ∑ w : H.V, pi w = 1 := by
    dsimp [pi]; rw [← Finset.sum_filter, ← Finset.sum_div, Host.sum_degR_side,
      div_self H.edgeCount_ne_zero]
  let pw : H.V → H.V → ℝ := fun w x => if H.graph.Adj w x then (H.degR w)⁻¹ else 0
  let tailProb : (Fin j → H.V) → ℝ := fun ψ =>
    treeWeight H T1 (fun i : Fin (j - 1 + 1) => ψ ⟨i.val, by omega⟩) / treeNorm H T1
  let qw : H.V → H.V → ℝ := fun w y =>
    (famWeight H T1 ((sideHomFinset H T1).filter fun ψ => ψ 0 = w ∧ ψ (Fin.last (j - 1)) = y) /
      treeNorm H T1) / (H.degR w / H.edgeCount)
  let cw : H.V → ℝ := fun w => ∑ x : H.V, ∑ y : H.V, if R.Adj x y then pw w x * qw w y else 0
  have hcw_nn : ∀ w, 0 ≤ cw w := fun w =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · refine mul_nonneg ?_ ?_
        · dsimp [pw]; split_ifs <;> [exact inv_nonneg.2 (H.degR_pos w).le; exact le_rfl]
        · exact div_nonneg (div_nonneg (famWeight_nonneg _ _ _) (treeNorm_pos _ _).le)
            (div_nonneg (H.degR_pos w).le H.edgeCount_pos.le)
      · exact le_rfl
  have hcw_bd : ∀ w : H.V, H.side w = !s₀ →
      cw w ^ (u * v) ≤ ((u + v).choose 2 : ℝ) * (1 / H.b) := by
    intro w hw
    have hpw_nn : ∀ x, 0 ≤ pw w x := fun x => by
      dsimp [pw]; split_ifs <;> [exact inv_nonneg.2 (H.degR_pos w).le; exact le_rfl]
    have hpw1 : ∑ x : H.V, pw w x = 1 := by
      dsimp [pw]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun x : H.V => H.graph.Adj w x).card = H.graph.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hcard]; exact mul_inv_cancel₀ (H.degR_ne_zero w)
    have hpw_le : ∀ x, pw w x ≤ 1 / H.b := by
      intro x; dsimp [pw]; split_ifs
      · rw [one_div]; exact inv_anti₀ H.hb (H.b_le_degR w)
      · exact div_nonneg zero_le_one H.hb.le
    have hqw_nn : ∀ y, 0 ≤ qw w y := fun y =>
      div_nonneg (div_nonneg (famWeight_nonneg _ _ _) (treeNorm_pos _ _).le)
        (div_nonneg (H.degR_pos w).le H.edgeCount_pos.le)
    have hqw1 : ∑ y : H.V, qw w y = 1 := by
      dsimp [qw]; rw [← Finset.sum_div, ← Finset.sum_div]
      have hfib : ∑ y : H.V, famWeight H T1
          ((sideHomFinset H T1).filter fun ψ => ψ 0 = w ∧ ψ (Fin.last (j - 1)) = y) =
          famWeight H T1 ((sideHomFinset H T1).filter fun ψ => ψ 0 = w) := by
        simp_rw [famWeight]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ψ : Fin (j - 1 + 1) → H.V => ψ (Fin.last (j - 1)))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr (by ext ψ; simp [and_assoc]) fun _ _ => rfl
      rw [hfib, famWeight, sum_treeWeight_root H T1 0 (by simpa [T1] using hw),
        mul_div_cancel_right₀ _ (treeNorm_ne_zero H T1),
        div_self (div_ne_zero (H.degR_ne_zero w) H.edgeCount_ne_zero)]
    have hqw_le : ∀ y, qw w y ≤ 1 / H.b := by
      intro y; dsimp [qw]
      have hne : (0 : Fin (j - 1 + 1)) ≠ Fin.last (j - 1) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hfix := famWeight_fix_two_le H T1 hne w y
      have hpos : 0 < H.degR w / H.edgeCount := div_pos (H.degR_pos w) H.edgeCount_pos
      rw [div_le_iff₀ hpos, mul_comm, one_div, ← div_eq_mul_inv]
      exact hfix
    exact bip_free_prob_pow_le R hu hv hfree (pw w) (qw w) hpw_nn hpw1 hqw_nn hqw1
      (div_nonneg zero_le_one H.hb.le) hpw_le hqw_le
  let E := (sideHomFinset H Tj).filter fun φ => R.Adj (φ 0) (φ (Fin.last j))
  have h1 : (⟨1, by omega⟩ : Fin (j + 1)).val = 1 := rfl
  have hside1 : ∀ φ : Fin (j + 1) → H.V, IsSideHom H Tj φ →
      H.side (φ ⟨1, by omega⟩) = !s₀ := fun φ hφ => by simpa [Tj] using hφ.1 ⟨1, by omega⟩
  have hprob_eq : famWeight H Tj E / treeNorm H Tj = ∑ w : H.V, pi w * cw w := by
    have hfib : famWeight H Tj E = ∑ w : H.V, famWeight H Tj (E.filter fun φ => φ ⟨1, by omega⟩ = w) := by
      simp_rw [famWeight]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Fin (j + 1) → H.V => φ ⟨1, by omega⟩)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : H.side w = !s₀
    · simp only [pi, hw, ↓reduceIte, cw]
      rw [Finset.mul_sum]
      have hfibx : famWeight H Tj (E.filter fun φ => φ ⟨1, by omega⟩ = w) =
          ∑ x : H.V, ∑ y : H.V, famWeight H Tj
            ((sideHomFinset H Tj).filter fun φ =>
              R.Adj x y ∧ φ 0 = x ∧ φ ⟨1, by omega⟩ = w ∧ φ (Fin.last j) = y) := by
        simp_rw [famWeight]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Fin (j + 1) → H.V => φ 0)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Fin (j + 1) → H.V => φ (Fin.last j))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext φ; simp only [E, Finset.mem_filter]; constructor
        · rintro ⟨⟨⟨⟨hφ, hr⟩, h1⟩, h0⟩, hl⟩; exact ⟨hφ, h0 ▸ hl ▸ hr, h0, h1, hl⟩
        · rintro ⟨hφ, hr, h0, h1, hl⟩; exact ⟨⟨⟨⟨hφ, h0.symm ▸ hl.symm ▸ hr⟩, h1⟩, h0⟩, hl⟩
      rw [hfibx, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : R.Adj x y
      · simp only [hxy, ↓reduceIte]
        by_cases hwx : H.graph.Adj w x
        · simp only [pw, hwx, ↓reduceIte, qw]
          have hcancel : H.degR w / H.edgeCount * ((H.degR w)⁻¹ *
              (famWeight H T1 ((sideHomFinset H T1).filter fun ψ =>
                ψ 0 = w ∧ ψ (Fin.last (j - 1)) = y) / treeNorm H T1 /
                (H.degR w / H.edgeCount))) =
              (H.degR w)⁻¹ * (famWeight H T1 ((sideHomFinset H T1).filter fun ψ =>
                ψ 0 = w ∧ ψ (Fin.last (j - 1)) = y) / treeNorm H T1) := by
            have hdne := H.degR_ne_zero w
            have hene := H.edgeCount_ne_zero
            field_simp
          rw [hcancel]
          simp_rw [famWeight, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_nbij'
            (fun φ => fun i : Fin (j - 1 + 1) => φ ⟨i.val + 1, by omega⟩)
            (fun ψ => fun i : Fin (j + 1) => if hi : i.val = 0 then x else ψ ⟨i.val - 1, by omega⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro φ hφ
            rcases Finset.mem_filter.1 hφ with ⟨hφs, _, _, h1, hl⟩
            have hhom : IsSideHom H Tj φ := (Finset.mem_filter.1 hφs).2
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, h1, ?_⟩
            · intro i
              rw [hhom.1 ⟨i.val + 1, by omega⟩]
              change (if (i.val + 1) % 2 = 0 then s₀ else !s₀) = if i.val % 2 = 0 then !s₀ else !!s₀
              cases s₀ <;> split_ifs <;> simp_all <;> omega
            · intro a b hab
              refine hhom.2 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ ?_
              rcases hab with h | h <;> dsimp [Tj, pathGraph'] at h ⊢ <;> omega
            · convert hl using 2; exact Fin.ext (by dsimp [Fin.last]; omega)
          · intro ψ hψ
            rcases Finset.mem_filter.1 hψ with ⟨hψs, h0, hl⟩
            have hhom : IsSideHom H T1 ψ := (Finset.mem_filter.1 hψs).2
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
              trivial, by simp, ?_, ?_⟩
            · intro i
              dsimp only
              split_ifs with hi
              · have hbip := H.bip _ _ hwx
                rw [hw] at hbip
                have hsx : H.side x = s₀ := by cases s₀ <;> cases h : H.side x <;> simp_all
                simp [Tj, hi, hsx]
              · rw [hhom.1 ⟨i.val - 1, by have := i.isLt; omega⟩]
                have hside_eq : (pathTree (j - 1) (!s₀)).side ⟨i.val - 1, by have := i.isLt; omega⟩ =
                    (pathTree j s₀).side i := by
                  change (if (i.val - 1) % 2 = 0 then !s₀ else !!s₀) = if i.val % 2 = 0 then s₀ else !s₀
                  have hi0 : i.val ≠ 0 := hi
                  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
                  · have h1 : (i.val - 1) % 2 = 1 := by omega
                    cases s₀ <;> simp only [h, h1] <;> decide
                  · have h1 : (i.val - 1) % 2 = 0 := by omega
                    cases s₀ <;> simp only [h, h1] <;> decide
                exact hside_eq
            · intro a b hab
              dsimp only
              rcases hab with h | h
              · have h' : a.val + 1 = b.val := h
                have hb : b.val ≠ 0 := by omega
                rw [dite_eq_right_iff.2 (fun h0' => (hb h0').elim)]
                split_ifs with ha
                · have hb1 : (⟨b.val - 1, by omega⟩ : Fin (j - 1 + 1)) = 0 := Fin.ext (by dsimp; omega)
                  rw [hb1, h0]; exact hwx.symm
                · exact hhom.2 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
              · have h' : b.val + 1 = a.val := h
                have ha : a.val ≠ 0 := by omega
                rw [dite_eq_right_iff.2 (fun h0' => (ha h0').elim)]
                split_ifs with hb
                · have ha1 : (⟨a.val - 1, by omega⟩ : Fin (j - 1 + 1)) = 0 := Fin.ext (by dsimp; omega)
                  rw [ha1, h0]; exact hwx
                · exact hhom.2 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ (Or.inr (by dsimp; omega))
            · simpa using h0
            · dsimp only
              rw [dite_eq_right_iff.2 (fun h => by simp [Fin.last] at h; omega)]
              convert hl using 2; exact Fin.ext (by dsimp [Fin.last])
          · intro φ hφ
            rcases Finset.mem_filter.1 hφ with ⟨_, _, h0, _, _⟩
            funext i; dsimp only; split_ifs with hi
            · have hi0 : i = 0 := Fin.ext hi
              rw [hi0, h0]
            · congr 1; exact Fin.ext (by dsimp; omega)
          · intro ψ _
            funext i; simp
          · intro φ hφ
            rcases Finset.mem_filter.1 hφ with ⟨hφs, _, _, h1, _⟩
            have hhom : IsSideHom H Tj φ := (Finset.mem_filter.1 hφs).2
            have hhom' : IsSideHom H T1 (fun i : Fin (j - 1 + 1) => φ ⟨i.val + 1, by omega⟩) := by
              refine ⟨fun i => ?_, fun a b hab => ?_⟩
              · rw [hhom.1 ⟨i.val + 1, by omega⟩]
                change (if (i.val + 1) % 2 = 0 then s₀ else !s₀) = if i.val % 2 = 0 then !s₀ else !!s₀
                cases s₀ <;> split_ifs <;> simp_all <;> omega
              · exact hhom.2 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
                  (by rcases hab with h | h
                      · have : a.val + 1 = b.val := h; exact Or.inl (by dsimp; omega)
                      · have : b.val + 1 = a.val := h; exact Or.inr (by dsimp; omega))
            rw [pathTree_prob_eq H (by omega) s₀ hhom, pathTree_prob_eq H (by omega) (!s₀) hhom']
            have hprod : ∏ i : Fin (j - 1), (H.degR (φ ⟨i.val + 1, by omega⟩))⁻¹ =
                (H.degR w)⁻¹ * ∏ i : Fin (j - 1 - 1), (H.degR (φ ⟨i.val + 1 + 1, by omega⟩))⁻¹ := by
              have h0m : (⟨0, by omega⟩ : Fin (j - 1)) ∈ Finset.univ := Finset.mem_univ _
              rw [← Finset.mul_prod_erase Finset.univ _ h0m]
              congr 1
              · simp [h1]
              · refine (Finset.prod_bij
                  (fun (i : Fin (j - 1 - 1)) _ => (⟨i.val + 1, by omega⟩ : Fin (j - 1)))
                  (fun i _ => Finset.mem_erase.2
                    ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩)
                  (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                  (fun i hi => by
                    have hne := (Finset.mem_erase.1 hi).1
                    have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
                    exact ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Finset.mem_univ _,
                      Fin.ext (by dsimp; omega)⟩)
                  (fun _ _ => rfl)).symm
            rw [hprod]; ring
        · simp only [pw, hwx, ↓reduceIte, zero_mul, mul_zero]
          have hempty : ((sideHomFinset H Tj).filter fun φ =>
              True ∧ φ 0 = x ∧ φ ⟨1, by omega⟩ = w ∧ φ (Fin.last j) = y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro φ hφ ⟨_, h0, h1, _⟩
            have hhom := (Finset.mem_filter.1 hφ).2
            have hadj := hhom.2 ⟨1, by omega⟩ 0 (Or.inr rfl)
            rw [h1, h0] at hadj; exact hwx hadj
          rw [hempty]; simp [famWeight]
      · simp [hxy, famWeight]
    · simp only [pi, hw, ↓reduceIte, zero_mul]
      have hempty : E.filter (fun φ => φ ⟨1, by omega⟩ = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro φ hφ h1
        have hhom := (Finset.mem_filter.1 (Finset.mem_filter.1 hφ).1).2
        exact hw (h1 ▸ hside1 φ hhom)
      simp [hempty, famWeight]
  rw [hprob_eq]
  have huv : 1 ≤ u * v := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  calc (∑ w : H.V, pi w * cw w) ^ (u * v)
      ≤ ∑ w : H.V, pi w * cw w ^ (u * v) :=
          prob_pow_sum_le Finset.univ pi cw (fun w _ => hpi_nn w) hpi1 (fun w _ => hcw_nn w) _ huv
    _ ≤ ∑ w : H.V, pi w * (((u + v).choose 2 : ℝ) * (1 / H.b)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : H.side w = !s₀
        · exact mul_le_mul_of_nonneg_left (hcw_bd w hw) (hpi_nn w)
        · simp [pi, hw]
    _ = ((u + v).choose 2 : ℝ) / H.b := by
        rw [← Finset.sum_mul, hpi1, one_mul, mul_one_div]

/-- `K_{u, v}`-freeness of the link graph when no `2k`-subdivision of `Inc(Hhyp)` appears. -/
lemma linkedGraph_bipFree_of_no_inc {V E : Type} [Fintype V] [Fintype E] {s : ℕ}
    (Hhyp : Hypergraph V E s) {k h : ℕ} (hk : 1 ≤ k)
    (hh : Fintype.card V + Fintype.card E + Fintype.card E * s * (2 * k - 1) ≤ h)
    {W : Type} (G : SimpleGraph W)
    (hno : IsEmpty ((subdivision (incidenceMultigraph Hhyp) (2 * k)).Copy G)) :
    ∀ A B : Finset W, A.card = Fintype.card V → B.card = Fintype.card E → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ (linkedGraph G (2 * k) h).Adj x y := by
  classical
  intro A B hA hB hdisj
  by_contra hall
  push Not at hall
  have eV : V ≃ A := Fintype.equivOfCardEq (by simp [hA])
  have eE : E ≃ B := Fintype.equivOfCardEq (by simp [hB])
  let f : V ⊕ E → W := Sum.elim (fun x => (eV x).1) (fun e => (eE e).1)
  have hf : Function.Injective f := by
    rintro (x₁ | e₁) (x₂ | e₂) heq
    · exact congrArg Sum.inl (eV.injective (Subtype.ext heq))
    · dsimp [f] at heq
      exact (Finset.disjoint_left.1 hdisj (eV x₁).2 (heq ▸ (eE e₂).2)).elim
    · dsimp [f] at heq
      exact (Finset.disjoint_right.1 hdisj (eE e₁).2 (heq ▸ (eV x₂).2)).elim
    · exact congrArg Sum.inr (eE.injective (Subtype.ext heq))
  have hlink : ∀ p : { p : E × V // p.2 ∈ Hhyp.inc p.1 },
      IsLinked G (2 * k) h (f ((incidenceMultigraph Hhyp).src p))
        (f ((incidenceMultigraph Hhyp).dst p)) :=
    fun p => hall _ (eV p.1.2).2 _ (eE p.1.1).2
  have hcardE : Fintype.card { p : E × V // p.2 ∈ Hhyp.inc p.1 } = Fintype.card E * s := by
    have eEq : { p : E × V // p.2 ∈ Hhyp.inc p.1 } ≃ Σ e : E, { v : V // v ∈ Hhyp.inc e } :=
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eEq, Fintype.card_sigma]
    simp [Fintype.card_coe, Hhyp.uniform]
  have hh' : Fintype.card (V ⊕ E) +
      Fintype.card { p : E × V // p.2 ∈ Hhyp.inc p.1 } * (2 * k - 1) ≤ h := by
    rw [Fintype.card_sum, hcardE]; exact hh
  exact hno.elim (exists_subdivision_copy_of_linked (incidenceMultigraph Hhyp) hk hh' G f hf hlink).some

/-- Section 5 bound on a single bad-path family `badPaths H η j s₀`. -/
lemma famWeight_badPaths_le_of_bipFree (H : Host) {k h η u v j : ℕ}
    (_hk : 1 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v) (hj2 : 2 ≤ j) (hjk : j ≤ 2 * k) (s₀ : Bool)
    (hη_str : h * (2 * k) + 2 * k + 1 ≤ η) (hη_rob : 2 * j ^ 2 ≤ η)
    (hfree : ∀ A B : Finset H.V, A.card = u → B.card = v → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ (linkedGraph H.graph (2 * k) h).Adj x y)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : ((u + v).choose 2 : ℝ) / H.b ≤ δ ^ (u * v)) :
    famWeight H (pathTree j s₀) (badPaths H η j s₀) / treeNorm H (pathTree j s₀) ≤
      2 * ((pathTree j s₀).numExtPairs : ℝ) * (η : ℝ) / H.b + δ := by
  classical
  obtain ⟨B', hB'sub, hB'rob, hB'loss⟩ := exists_robust_badPaths H hj2 hη_rob s₀
  have hsplit : famWeight H (pathTree j s₀) (badPaths H η j s₀) =
      famWeight H (pathTree j s₀) (badPaths H η j s₀ \ B') +
        famWeight H (pathTree j s₀) B' := by
    rw [famWeight_sdiff hB'sub]; ring
  rw [hsplit, add_div]
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ (treeNorm_pos _ _)]
    calc famWeight H (pathTree j s₀) (badPaths H η j s₀ \ B')
        ≤ 2 * ((pathTree j s₀).numExtPairs : ℝ) * (η : ℝ) * treeNorm H (pathTree j s₀) / H.b :=
            hB'loss
      _ = 2 * ((pathTree j s₀).numExtPairs : ℝ) * (η : ℝ) / H.b * treeNorm H (pathTree j s₀) := by
            ring
  · let l := max 1 (j - k)
    have hl1 : 1 ≤ l := le_max_left _ _
    have hjkl : j ≤ k + l := by dsimp [l]; omega
    have hlj : 2 * l ≤ j := by dsimp [l]; omega
    let R := linkedGraph H.graph (2 * k) h
    let D := (sideHomFinset H (pathTree (2 * l) s₀)).filter fun ψ => R.Adj (ψ 0) (ψ (Fin.last (2 * l)))
    have hB'hom : ∀ φ ∈ B', IsSideHom H (pathTree j s₀) φ :=
      fun φ hφ => (badPaths_subset_copy (hB'sub hφ)).1
    have hB'eq : B' = B'.filter (fun φ => subpathMap j (2 * l) 0 (by omega) φ ∈ D) := by
      symm; rw [Finset.filter_eq_self]
      intro φ hφ
      have hcopy := badPaths_subset_copy (hB'sub hφ)
      have hsub := hcopy.1.subpath (j' := 2 * l) (a := 0) (by omega)
      rw [pathSide_zero] at hsub
      have hlink : R.Adj (φ 0) (φ ⟨0 + 2 * l, by omega⟩) :=
        lem_stretch hB'rob hj2 hjk hl1 hjkl hlj hφ (a := 0) (by omega) hη_str
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩, by
        simpa [subpathMap, Fin.last] using hlink⟩
    have hproj := famWeight_subpath_le (H := H) (j := j) (j' := 2 * l) (a := 0) (by omega) s₀ hB'hom
      (by simpa [pathSide_zero] using D)
    rw [pathSide_zero] at hproj
    rw [hB'eq]
    refine hproj.trans ?_
    have hdiff := lem_diffuse H R hu hv (by omega : 2 ≤ 2 * l) s₀ hfree
    have huv_ne : u * v ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact le_of_pow_le_pow_left₀ huv_ne hδ_nn (hdiff.trans hδ)

/-- Maximum `numExtPairs` over path trees of length `2 ≤ j ≤ L` on either starting side. -/
noncomputable def maxPathExtPairs (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 L,
    (((pathTree j false).numExtPairs : ℝ) + ((pathTree j true).numExtPairs : ℝ))

private lemma numExtPairs_pathTree_le_max (L : ℕ) {j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ L) (s₀ : Bool) :
    ((pathTree j s₀).numExtPairs : ℝ) ≤ maxPathExtPairs L := by
  have hmem : j ∈ Finset.Icc 2 L := Finset.mem_Icc.2 ⟨hj2, hjL⟩
  have hle := Finset.single_le_sum (f := fun i =>
    ((pathTree i false).numExtPairs : ℝ) + ((pathTree i true).numExtPairs : ℝ))
    (fun _ _ => by positivity) hmem
  dsimp only [maxPathExtPairs]
  cases s₀ <;> linarith [show (0 : ℝ) ≤ ((pathTree j false).numExtPairs : ℝ) by positivity,
    show (0 : ℝ) ≤ ((pathTree j true).numExtPairs : ℝ) by positivity]

/-- **Section 5 corollary**: for any `j`-edge path (`1 ≤ j ≤ 2k`) embedded in a bipartite tree `T`,
the probability that a stationary map on `T` is injective yet the embedded path is not retained
is bounded by `(j + 1)^2 * (2 * maxPathExtPairs (2k) * η / H.b + δ)`. -/
lemma famWeight_not_retained_embedded_le (H : Host) {T : BipTree} {S : Finset T.V}
    (hS : T.IsSubtree S) {k h η u v j : ℕ} {s₀ : Bool}
    (e : (pathTree j s₀).Iso (T.sub S hS))
    (hk : 1 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v) (hj1 : 1 ≤ j) (hjk : j ≤ 2 * k)
    (hη_str : h * (2 * k) + 2 * k + 1 ≤ η) (hη_rob : 2 * (2 * k) ^ 2 ≤ η)
    (hfree : ∀ A B : Finset H.V, A.card = u → B.card = v → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ (linkedGraph H.graph (2 * k) h).Adj x y)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : ((u + v).choose 2 : ℝ) / H.b ≤ δ ^ (u * v)) :
    famWeight H T ((sideHomFinset H T).filter fun φ =>
        Function.Injective φ ∧ restrictMap S φ ∘ e.toIso ∉ retainedPaths H η j s₀) /
      treeNorm H T ≤
      ((j + 1) * (j + 1) : ℝ) * (2 * maxPathExtPairs (2 * k) * (η : ℝ) / H.b + δ) := by
  classical
  let idx := (Finset.Icc 2 j) ×ˢ (Finset.range (j + 1))
  let badEv : ℕ × ℕ → Finset (T.V → H.V) := fun p =>
    if ha : p.2 + p.1 ≤ j then
      (sideHomFinset H T).filter fun φ =>
        subpathMap j p.1 p.2 ha (restrictMap S φ ∘ e.toIso) ∈ badPaths H η p.1 (pathSide s₀ p.2)
    else ∅
  have hcov : ((sideHomFinset H T).filter fun φ =>
      Function.Injective φ ∧ restrictMap S φ ∘ e.toIso ∉ retainedPaths H η j s₀) ⊆
      idx.biUnion badEv := by
    intro φ hφ
    rcases Finset.mem_filter.1 hφ with ⟨hφs, hinj, hnr⟩
    have hhom : IsSideHom H T φ := (Finset.mem_filter.1 hφs).2
    have hcopy : IsCopy H (pathTree j s₀) (restrictMap S φ ∘ e.toIso) :=
      e.isCopy_comp.2 (IsCopy.restrict hS ⟨hhom, hinj⟩)
    obtain ⟨j', a, ha, hj'2, hbad⟩ := not_retained_exists_bad hj1 hcopy hnr
    refine Finset.mem_biUnion.2 ⟨(j', a), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hj'2, by omega⟩, Finset.mem_range.2 (by omega)⟩
    · simp only [badEv, ha, ↓reduceDIte, Finset.mem_filter]; exact ⟨hφs, hbad⟩
  let M : ℝ := 2 * maxPathExtPairs (2 * k) * (η : ℝ) / H.b + δ
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ maxPathExtPairs (2 * k) := Finset.sum_nonneg fun _ _ => by positivity
    have : 0 ≤ H.b := H.hb.le
    dsimp [M]; positivity
  have hterm : ∀ p ∈ idx, famWeight H T (badEv p) / treeNorm H T ≤ M := by
    rintro ⟨j', a⟩ hp
    rcases Finset.mem_product.1 hp with ⟨hj'm, _⟩
    rcases Finset.mem_Icc.1 hj'm with ⟨hj'2, hj'j⟩
    dsimp only [badEv]
    split_ifs with ha
    · have hS' : (pathTree j s₀).IsSubtree (pathIcc j a (a + j')) :=
        pathTree_isSubtree_Icc j s₀ (by omega) ha
      let f : Fin (j' + 1) → T.V := fun i => (e.toIso ⟨a + i.val, by omega⟩).1
      have hf_inj : Function.Injective f := fun x y hxy => by
        have := e.toIso.injective (Subtype.ext hxy)
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hf_adj : ∀ x y, T.graph.Adj (f x) (f y) ↔ (pathTree j' (pathSide s₀ a)).graph.Adj x y := by
        intro x y
        change (T.sub S hS).graph.Adj (e.toIso _) (e.toIso _) ↔ _
        rw [e.toIso.map_rel_iff]
        change (a + x.val + 1 = a + y.val ∨ a + y.val + 1 = a + x.val) ↔
          (x.val + 1 = y.val ∨ y.val + 1 = x.val)
        omega
      have hf_side : ∀ x, T.side (f x) = (pathTree j' (pathSide s₀ a)).side x := by
        intro x
        change (T.sub S hS).side (e.toIso _) = _
        rw [e.map_side]
        change pathSide s₀ (a + x.val) = pathSide (pathSide s₀ a) x.val
        exact (pathSide_add s₀ a x.val).symm
      let e' := isoImage (T₁ := pathTree j' (pathSide s₀ a)) (T₂ := T) f hf_inj hf_adj hf_side
      have hproj := famWeight_iso_sub_le (F := sideHomFinset H T)
        (isSubtree_image (T₁ := pathTree j' (pathSide s₀ a)) (T₂ := T) f hf_inj hf_adj) e'
        (fun φ hφ => (Finset.mem_filter.1 hφ).2) (badPaths H η j' (pathSide s₀ a))
      have heq : ((sideHomFinset H T).filter fun φ =>
          subpathMap j j' a ha (restrictMap S φ ∘ e.toIso) ∈ badPaths H η j' (pathSide s₀ a)) =
          ((sideHomFinset H T).filter fun φ =>
            restrictMap _ φ ∘ e'.toIso ∈ badPaths H η j' (pathSide s₀ a)) := rfl
      rw [heq]
      refine hproj.trans ?_
      have hη' : 2 * j' ^ 2 ≤ η := le_trans (by nlinarith) hη_rob
      have hbp := famWeight_badPaths_le_of_bipFree H hk hu hv hj'2 (by omega)
        (pathSide s₀ a) hη_str hη' hfree hδ_nn hδ
      have hmax := numExtPairs_pathTree_le_max (2 * k) hj'2 (by omega) (pathSide s₀ a)
      have h1 : 2 * ((pathTree j' (pathSide s₀ a)).numExtPairs : ℝ) * (η : ℝ) / H.b ≤
          2 * maxPathExtPairs (2 * k) * (η : ℝ) / H.b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax zero_le_two) (Nat.cast_nonneg _)) H.hb.le
      linarith
    · simp [famWeight, hM_nn]
  have hcard : (idx.card : ℝ) ≤ ((j + 1) * (j + 1) : ℝ) := by
    have : idx.card ≤ (j + 1) * (j + 1) := by
      simp only [idx, Finset.card_product, Nat.card_Icc, Finset.card_range]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  calc famWeight H T _ / treeNorm H T
      ≤ famWeight H T (idx.biUnion badEv) / treeNorm H T :=
          div_le_div_of_nonneg_right (famWeight_mono hcov) (treeNorm_pos H T).le
    _ ≤ (∑ p ∈ idx, famWeight H T (badEv p)) / treeNorm H T :=
          div_le_div_of_nonneg_right (famWeight_biUnion_le' H T idx badEv) (treeNorm_pos H T).le
    _ = ∑ p ∈ idx, famWeight H T (badEv p) / treeNorm H T := Finset.sum_div _ _ _
    _ ≤ ∑ _p ∈ idx, M := Finset.sum_le_sum hterm
    _ = (idx.card : ℝ) * M := by simp
    _ ≤ ((j + 1) * (j + 1) : ℝ) * M := mul_le_mul_of_nonneg_right hcard hM_nn

/-! ## Section 3: Spider indexing, subtree embeddings, and initial good copies `S₀` -/

/-- The vertex at distance `r` along leg `i` of a spider (`r = 0` is the centre `.inl ()`). -/
def spiderPt {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (r : ℕ) (hr : r ≤ len i) :
    Unit ⊕ Σ i : Fin s, Fin (len i) :=
  if h : r = 0 then .inl () else .inr ⟨i, ⟨r - 1, by omega⟩⟩

@[simp] private lemma spiderPt_zero {s : ℕ} (len : Fin s → ℕ) (i : Fin s) :
    spiderPt len i 0 (Nat.zero_le _) = .inl () := rfl

private lemma spiderPt_succ {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (r : ℕ) (hr : r + 1 ≤ len i) :
    spiderPt len i (r + 1) hr = .inr ⟨i, ⟨r, by omega⟩⟩ := rfl

private lemma spiderPt_eq_iff {s : ℕ} {len : Fin s → ℕ} {i₁ i₂ : Fin s} {r₁ r₂ : ℕ}
    (h₁ : r₁ ≤ len i₁) (h₂ : r₂ ≤ len i₂) :
    spiderPt len i₁ r₁ h₁ = spiderPt len i₂ r₂ h₂ ↔
      (r₁ = 0 ∧ r₂ = 0) ∨ (i₁ = i₂ ∧ r₁ = r₂) := by
  dsimp [spiderPt]
  split_ifs with hz₁ hz₂ hz₂
  · simp [hz₁, hz₂]
  · constructor
    · intro h; cases h
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact (hz₂ (by omega)).elim
  · constructor
    · intro h; cases h
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact (hz₁ (by omega)).elim
  · constructor
    · intro h
      have hs := Sum.inr.inj h
      have hi : i₁ = i₂ := congrArg Sigma.fst hs
      subst hi
      have hr := congrArg (fun x : Fin (len i₁) => x.val) (eq_of_heq (Sigma.ext_iff.1 hs).2)
      dsimp at hr
      exact Or.inr ⟨rfl, by omega⟩
    · rintro (⟨h, _⟩ | ⟨rfl, rfl⟩)
      · exact (hz₁ h).elim
      · rfl

private lemma spiderPt_side {s : ℕ} (len : Fin s → ℕ) (s₀ : Bool) (i : Fin s) (r : ℕ)
    (hr : r ≤ len i) :
    (spiderTree s len s₀).side (spiderPt len i r hr) = pathSide s₀ r := by
  cases r with
  | zero => simp [spiderPt, pathSide]
  | succ r =>
    simp only [spiderPt_succ, pathSide]
    change (if r % 2 = 1 then s₀ else !s₀) = if (r + 1) % 2 = 0 then s₀ else !s₀
    cases s₀ <;> split_ifs <;> simp_all <;> omega

private lemma spiderPt_adj_same {s : ℕ} {len : Fin s → ℕ} {i : Fin s} {r₁ r₂ : ℕ}
    (h₁ : r₁ ≤ len i) (h₂ : r₂ ≤ len i) :
    (spiderGraph s len).Adj (spiderPt len i r₁ h₁) (spiderPt len i r₂ h₂) ↔
      r₁ + 1 = r₂ ∨ r₂ + 1 = r₁ := by
  cases r₁ with
  | zero =>
    cases r₂ with
    | zero => simp [spiderGraph]
    | succ r₂ => simp [spiderPt_succ, spiderGraph]
  | succ r₁ =>
    cases r₂ with
    | zero => simp [spiderPt_succ, spiderGraph]
    | succ r₂ => simp [spiderPt_succ, spiderGraph]

private lemma spiderPt_adj_diff {s : ℕ} {len : Fin s → ℕ} {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂)
    {r₁ r₂ : ℕ} (h₁ : r₁ ≤ len i₁) (h₂ : r₂ ≤ len i₂) :
    (spiderGraph s len).Adj (spiderPt len i₁ r₁ h₁) (spiderPt len i₂ r₂ h₂) ↔
      (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) := by
  cases r₁ with
  | zero =>
    cases r₂ with
    | zero => simp [spiderGraph]
    | succ r₂ => simp [spiderPt_succ, spiderGraph]
  | succ r₁ =>
    cases r₂ with
    | zero => simp [spiderPt_succ, spiderGraph]
    | succ r₂ => simp [spiderPt_succ, spiderGraph, hne]

/-- The leaf of leg `i` of a spider with `1 ≤ len i`. -/
def spiderLeaf {s : ℕ} (len : Fin s → ℕ) (hlen : ∀ i, 1 ≤ len i) (i : Fin s) :
    Unit ⊕ Σ i : Fin s, Fin (len i) :=
  .inr ⟨i, ⟨len i - 1, Nat.sub_lt (hlen i) Nat.one_pos⟩⟩

private lemma spiderPt_len {s : ℕ} (len : Fin s → ℕ) (hlen : ∀ i, 1 ≤ len i) (i : Fin s) :
    spiderPt len i (len i) le_rfl = spiderLeaf len hlen i := by
  simp only [spiderPt, spiderLeaf, show len i ≠ 0 by have := hlen i; omega, ↓reduceDIte]

/-- The `(a + b)`-edge path descending `a` steps on leg `i₁` to the centre and ascending `b` steps
on leg `i₂`. -/
def twoLegPt {s : ℕ} (len : Fin s → ℕ) (i₁ i₂ : Fin s) (a b : ℕ)
    (ha : a ≤ len i₁) (hb : b ≤ len i₂) (t : Fin (a + b + 1)) :
    Unit ⊕ Σ i : Fin s, Fin (len i) :=
  if h : t.val ≤ a then spiderPt len i₁ (a - t.val) (by omega)
  else spiderPt len i₂ (t.val - a) (by omega)

private lemma twoLegPt_injective {s : ℕ} {len : Fin s → ℕ} {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂)
    {a b : ℕ} (ha : a ≤ len i₁) (hb : b ≤ len i₂) :
    Function.Injective (twoLegPt len i₁ i₂ a b ha hb) := by
  intro x y hxy
  dsimp [twoLegPt] at hxy
  split_ifs at hxy with hx hy hy
  · rw [spiderPt_eq_iff] at hxy; exact Fin.ext (by omega)
  · rw [spiderPt_eq_iff] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨he, _⟩
    · omega
    · exact (hne he).elim
  · rw [spiderPt_eq_iff] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨he, _⟩
    · omega
    · exact (hne he.symm).elim
  · rw [spiderPt_eq_iff] at hxy; exact Fin.ext (by omega)

private lemma twoLegPt_adj_iff {s : ℕ} {len : Fin s → ℕ} {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂)
    {a b : ℕ} (ha : a ≤ len i₁) (hb : b ≤ len i₂) (x y : Fin (a + b + 1)) :
    (spiderGraph s len).Adj (twoLegPt len i₁ i₂ a b ha hb x) (twoLegPt len i₁ i₂ a b ha hb y) ↔
      (pathGraph' (a + b)).Adj x y := by
  dsimp [twoLegPt, pathGraph']
  split_ifs with hx hy hy
  · rw [spiderPt_adj_same]; omega
  · rw [spiderPt_adj_diff hne]; omega
  · rw [spiderPt_adj_diff hne.symm]; omega
  · rw [spiderPt_adj_same]; omega

private lemma twoLegPt_side {s : ℕ} (len : Fin s → ℕ) (s₀ : Bool) (i₁ i₂ : Fin s)
    {a b : ℕ} (ha : a ≤ len i₁) (hb : b ≤ len i₂) (t : Fin (a + b + 1)) :
    (spiderTree s len s₀).side (twoLegPt len i₁ i₂ a b ha hb t) =
      (pathTree (a + b) (pathSide s₀ a)).side t := by
  by_cases ht : t.val ≤ a
  · have hpt : twoLegPt len i₁ i₂ a b ha hb t = spiderPt len i₁ (a - t.val) (by omega) := by
      simp [twoLegPt, ht]
    rw [hpt, spiderPt_side]
    change pathSide s₀ (a - t.val) = pathSide (pathSide s₀ a) t.val
    rw [pathSide_add]; dsimp [pathSide]; cases s₀ <;> split_ifs <;> simp_all <;> omega
  · have hpt : twoLegPt len i₁ i₂ a b ha hb t = spiderPt len i₂ (t.val - a) (by omega) := by
      simp [twoLegPt, ht]
    rw [hpt, spiderPt_side]
    change pathSide s₀ (t.val - a) = pathSide (pathSide s₀ a) t.val
    rw [pathSide_add]; dsimp [pathSide]; cases s₀ <;> split_ifs <;> simp_all <;> omega

private noncomputable def twoLegIso {s : ℕ} (len : Fin s → ℕ) (s₀ : Bool) {i₁ i₂ : Fin s}
    (hne : i₁ ≠ i₂) {a b : ℕ} (ha : a ≤ len i₁) (hb : b ≤ len i₂) :
    (pathTree (a + b) (pathSide s₀ a)).Iso
      ((spiderTree s len s₀).sub _
        (isSubtree_image (T₁ := pathTree (a + b) (pathSide s₀ a)) (T₂ := spiderTree s len s₀)
          (twoLegPt len i₁ i₂ a b ha hb) (twoLegPt_injective hne ha hb)
          (twoLegPt_adj_iff hne ha hb))) :=
  isoImage (T₁ := pathTree (a + b) (pathSide s₀ a)) (T₂ := spiderTree s len s₀)
    (twoLegPt len i₁ i₂ a b ha hb) (twoLegPt_injective hne ha hb)
    (twoLegPt_adj_iff hne ha hb) (twoLegPt_side len s₀ i₁ i₂ ha hb)

/-- Single-leg path embedding `Fin (len i + 1) → spiderV`. -/
def legPathPt {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (t : Fin (len i + 1)) :
    Unit ⊕ Σ i : Fin s, Fin (len i) :=
  spiderPt len i t.val (by omega)

private lemma legPathPt_injective {s : ℕ} (len : Fin s → ℕ) (i : Fin s) :
    Function.Injective (legPathPt len i) := by
  intro x y h; rw [legPathPt, legPathPt, spiderPt_eq_iff] at h; exact Fin.ext (by omega)

private lemma legPathPt_adj_iff {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (x y : Fin (len i + 1)) :
    (spiderGraph s len).Adj (legPathPt len i x) (legPathPt len i y) ↔
      (pathGraph' (len i)).Adj x y :=
  spiderPt_adj_same _ _

private lemma legPathPt_side {s : ℕ} (len : Fin s → ℕ) (s₀ : Bool) (i : Fin s)
    (t : Fin (len i + 1)) :
    (spiderTree s len s₀).side (legPathPt len i t) = (pathTree (len i) s₀).side t :=
  spiderPt_side len s₀ i t.val (by omega)

/-- Outer tail embedding `Fin (len i - r) → spiderV` starting at `.inr ⟨i, r⟩`. -/
private def legTailPt {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (r : ℕ) (hr : r + 1 < len i)
    (t : Fin (len i - (r + 1) + 1)) : Unit ⊕ Σ i : Fin s, Fin (len i) :=
  .inr ⟨i, ⟨r + t.val, by omega⟩⟩

private lemma legTailPt_injective {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (r : ℕ)
    (hr : r + 1 < len i) : Function.Injective (legTailPt len i r hr) := by
  intro x y h
  have hs := Sum.inr.inj h
  have hv := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs).2)
  dsimp at hv; exact Fin.ext (by omega)

private lemma legTailPt_adj_iff {s : ℕ} (len : Fin s → ℕ) (i : Fin s) (r : ℕ)
    (hr : r + 1 < len i) (x y : Fin (len i - (r + 1) + 1)) :
    (spiderGraph s len).Adj (legTailPt len i r hr x) (legTailPt len i r hr y) ↔
      (pathGraph' (len i - (r + 1))).Adj x y := by
  simp only [legTailPt, spiderGraph, pathGraph', true_and]; omega

private lemma legTailPt_side {s : ℕ} (len : Fin s → ℕ) (s₀ : Bool) (i : Fin s) (r : ℕ)
    (hr : r + 1 < len i) (t : Fin (len i - (r + 1) + 1)) :
    (spiderTree s len s₀).side (legTailPt len i r hr t) =
      (pathTree (len i - (r + 1)) (pathSide s₀ (r + 1))).side t := by
  have h := spiderPt_side len s₀ i (r + 1 + t.val) (by omega)
  have hpt : spiderPt len i (r + 1 + t.val) (by omega) = legTailPt len i r hr t := by
    simp [spiderPt, legTailPt, show r + 1 + t.val - 1 = r + t.val by omega]
  rw [hpt, ← pathSide_add] at h
  exact h

/-- Prefix vertex inclusion `spiderV ℓ' → spiderV ℓ` for `ℓ' ≤ ℓ`. -/
def spiderPrefixInc {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i) :
    (Unit ⊕ Σ i : Fin s, Fin (ℓ' i)) → (Unit ⊕ Σ i : Fin s, Fin (ℓ i))
  | .inl () => .inl ()
  | .inr ⟨i, ⟨r, hr⟩⟩ => .inr ⟨i, ⟨r, lt_of_lt_of_le hr (h i)⟩⟩

/-- Prefix vertex subset inside `spiderTree s ℓ s₀` for any `ℓ' : Fin s → ℕ`. -/
noncomputable def spiderPrefixSet {s : ℕ} (ℓ ℓ' : Fin s → ℕ) :
    Finset (Unit ⊕ Σ i : Fin s, Fin (ℓ i)) := by
  classical
  exact Finset.univ.filter fun u => match u with | .inl _ => True | .inr p => p.2.val < ℓ' p.1

/-- Restriction of a spider map from leg lengths `ℓ` to `ℓ' ≤ ℓ`. -/
def spiderPrefixMap {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i) {α : Type*}
    (φ : (Unit ⊕ Σ i : Fin s, Fin (ℓ i)) → α) : (Unit ⊕ Σ i : Fin s, Fin (ℓ' i)) → α :=
  φ ∘ spiderPrefixInc h

private lemma spiderPrefixInc_injective {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i) :
    Function.Injective (spiderPrefixInc h) := by
  rintro (⟨⟩ | ⟨i₁, ⟨r₁, hr₁⟩⟩) (⟨⟩ | ⟨i₂, ⟨r₂, hr₂⟩⟩) heq
  · rfl
  · cases heq
  · cases heq
  · have hs := Sum.inr.inj heq
    have hi : i₁ = i₂ := congrArg Sigma.fst hs; subst hi
    have hr := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs).2)
    dsimp at hr; subst hr; rfl

private lemma spiderPrefixInc_adj_iff {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i)
    (x y : Unit ⊕ Σ i : Fin s, Fin (ℓ' i)) :
    (spiderGraph s ℓ).Adj (spiderPrefixInc h x) (spiderPrefixInc h y) ↔
      (spiderGraph s ℓ').Adj x y := by
  rcases x with ⟨⟩ | ⟨i₁, ⟨r₁, hr₁⟩⟩ <;> rcases y with ⟨⟩ | ⟨i₂, ⟨r₂, hr₂⟩⟩ <;>
    simp [spiderPrefixInc, spiderGraph]

private lemma spiderPrefixInc_side {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i) (s₀ : Bool)
    (x : Unit ⊕ Σ i : Fin s, Fin (ℓ' i)) :
    (spiderTree s ℓ s₀).side (spiderPrefixInc h x) = (spiderTree s ℓ' s₀).side x := by
  rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩ <;> rfl

private lemma image_spiderPrefixInc {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i) :
    Finset.univ.image (spiderPrefixInc h) = spiderPrefixSet ℓ ℓ' := by
  classical
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, spiderPrefixSet, Finset.mem_filter]
  rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩
  · exact ⟨fun _ => trivial, fun _ => ⟨.inl (), rfl⟩⟩
  · constructor
    · rintro ⟨⟨⟩ | ⟨j, ⟨m, hm⟩⟩, heq⟩
      · cases heq
      · have hs := Sum.inr.inj heq
        have hi : j = i := congrArg Sigma.fst hs; subst hi
        have hrm := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs).2)
        subst hrm; exact hm
    · intro hr'; exact ⟨.inr ⟨i, ⟨r, hr'⟩⟩, rfl⟩

private lemma isSubtree_spiderPrefixSet {s : ℕ} {ℓ ℓ' : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i)
    (s₀ : Bool) : (spiderTree s ℓ s₀).IsSubtree (spiderPrefixSet ℓ ℓ') := by
  rw [← image_spiderPrefixInc h]
  exact isSubtree_image (T₁ := spiderTree s ℓ' s₀) (T₂ := spiderTree s ℓ s₀)
    (spiderPrefixInc h) (spiderPrefixInc_injective h) (spiderPrefixInc_adj_iff h)

private noncomputable def spiderPrefixIso {s : ℕ} {ℓ' ℓ : Fin s → ℕ} (h : ∀ i, ℓ' i ≤ ℓ i)
    (s₀ : Bool) :
    (spiderTree s ℓ' s₀).Iso ((spiderTree s ℓ s₀).sub _
      (isSubtree_image (T₁ := spiderTree s ℓ' s₀) (T₂ := spiderTree s ℓ s₀)
        (spiderPrefixInc h) (spiderPrefixInc_injective h) (spiderPrefixInc_adj_iff h))) :=
  isoImage (T₁ := spiderTree s ℓ' s₀) (T₂ := spiderTree s ℓ s₀)
    (spiderPrefixInc h) (spiderPrefixInc_injective h)
    (spiderPrefixInc_adj_iff h) (spiderPrefixInc_side h s₀)

private lemma spiderTree_branch_center {s : ℕ} {len : Fin s → ℕ} (s₀ : Bool) (i : Fin s)
    (hi : 1 ≤ len i) :
    (spiderTree s len s₀).branch (.inl ()) (.inr ⟨i, ⟨0, hi⟩⟩) =
      Finset.univ.image (legPathPt len i) := by
  have hadj : (spiderTree s len s₀).graph.Adj (.inl ()) (.inr ⟨i, ⟨0, hi⟩⟩) := rfl
  refine branch_eq_of_closed hadj
    (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩) ?_ ?_
  · intro x hx hxu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
    have ht0 : 1 ≤ t.val := by
      rcases eq_or_lt_of_le (Nat.zero_le t.val) with h0 | h0
      · exfalso; apply hxu; simp [legPathPt, ← h0]
      · omega
    have hwalk : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ len i),
        ((spiderTree s len s₀).graph.induce ({.inl ()}ᶜ : Set _)).Reachable
          ⟨.inr ⟨i, ⟨m - 1, by omega⟩⟩, Sum.inr_ne_inl⟩
          ⟨.inr ⟨i, ⟨0, hi⟩⟩, Sum.inr_ne_inl⟩ := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hm2
        cases m with
        | zero => exact .refl _
        | succ m =>
          have hstep : ((spiderTree s len s₀).graph.induce ({.inl ()}ᶜ : Set _)).Adj
              ⟨.inr ⟨i, ⟨m + 1, by omega⟩⟩, Sum.inr_ne_inl⟩
              ⟨.inr ⟨i, ⟨m, by omega⟩⟩, Sum.inr_ne_inl⟩ := ⟨rfl, Or.inr rfl⟩
          exact hstep.reachable.trans (ih (by omega) (by omega))
    have hpt : legPathPt len i t = .inr ⟨i, ⟨t.val - 1, by omega⟩⟩ := by
      simp [legPathPt, spiderPt, show t.val ≠ 0 by omega]
    convert hwalk t.val ht0 (by omega) using 1
    exact Subtype.ext hpt
  · intro x hx hxu y hxy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
    have ht0 : t.val ≠ 0 := fun h => hxu (by simp [legPathPt, spiderPt, h])
    have hpt : legPathPt len i t = .inr ⟨i, ⟨t.val - 1, by omega⟩⟩ := by
      simp [legPathPt, spiderPt, ht0]
    rw [hpt] at hxy
    rcases y with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rcases hxy with ⟨hij, hstep⟩; dsimp at hij; subst hij
      exact Finset.mem_image.2 ⟨⟨m + 1, by omega⟩, Finset.mem_univ _, by simp [legPathPt, spiderPt_succ]⟩

private lemma spiderTree_branch_tail {s : ℕ} {len : Fin s → ℕ} (s₀ : Bool) (i : Fin s)
    (r : ℕ) (hr : r + 1 < len i) :
    (spiderTree s len s₀).branch (.inr ⟨i, ⟨r, by omega⟩⟩) (.inr ⟨i, ⟨r + 1, hr⟩⟩) =
      Finset.univ.image (legTailPt len i r hr) := by
  let u : (spiderTree s len s₀).V := .inr ⟨i, ⟨r, by omega⟩⟩
  let w : (spiderTree s len s₀).V := .inr ⟨i, ⟨r + 1, hr⟩⟩
  have hadj : (spiderTree s len s₀).graph.Adj u w := ⟨rfl, Or.inl rfl⟩
  refine branch_eq_of_closed hadj
    (Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [legTailPt, u]⟩)
    (Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp [legTailPt, w]⟩) ?_ ?_
  · intro x hx hxu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
    have ht0 : 1 ≤ t.val := by
      rcases eq_or_lt_of_le (Nat.zero_le t.val) with h0 | h0
      · exfalso; apply hxu; simp [legTailPt, u, ← h0]
      · omega
    have hwalk : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd2 : r + d < len i),
        ((spiderTree s len s₀).graph.induce ({u}ᶜ : Set _)).Reachable
          ⟨.inr ⟨i, ⟨r + d, hd2⟩⟩, fun h => by
            have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj h)).2)
            dsimp at this; omega⟩
          ⟨w, hadj.ne'⟩ := by
      intro d
      induction d with
      | zero => intro h; omega
      | succ d ih =>
        intro _ hd2
        cases d with
        | zero => exact .refl _
        | succ d =>
          have hstep : ((spiderTree s len s₀).graph.induce ({u}ᶜ : Set _)).Adj
              ⟨.inr ⟨i, ⟨r + (d + 2), hd2⟩⟩, fun h => by
                have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj h)).2)
                dsimp at this; omega⟩
              ⟨.inr ⟨i, ⟨r + (d + 1), by omega⟩⟩, fun h => by
                have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj h)).2)
                dsimp at this; omega⟩ := ⟨rfl, Or.inr (by dsimp; omega)⟩
          exact hstep.reachable.trans (ih (by omega) (by omega))
    exact hwalk t.val ht0 (by omega)
  · intro x hx hxu y hxy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
    have ht0 : 1 ≤ t.val := by
      rcases eq_or_lt_of_le (Nat.zero_le t.val) with h0 | h0
      · exfalso; apply hxu; simp [legTailPt, u, ← h0]
      · omega
    rcases y with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩
    · have : r + t.val = 0 := hxy; omega
    · rcases hxy with ⟨hij, hstep⟩; dsimp at hij hstep; subst hij
      exact Finset.mem_image.2 ⟨⟨m - r, by omega⟩, Finset.mem_univ _, by
        simp [legTailPt, show r + (m - r) = m by omega]⟩

private lemma spiderTree_branch_inward {s : ℕ} {len : Fin s → ℕ} (s₀ : Bool) (i : Fin s)
    (r : ℕ) (hr : r < len i) :
    (spiderTree s len s₀).branch (.inr ⟨i, ⟨r, hr⟩⟩) (spiderPt len i r (by omega)) =
      Finset.univ.image (spiderPrefixInc (ℓ' := Function.update len i (r + 1)) (ℓ := len)
        (fun j => if hj : j = i then by simp [hj]; omega else by simp [hj])) := by
  let ℓ' := Function.update len i (r + 1)
  classical
  have hle : ∀ j, ℓ' j ≤ len j := fun j => by
    by_cases hj : j = i
    · simp [ℓ', hj]; omega
    · simp [ℓ', hj]
  rw [image_spiderPrefixInc hle]
  let u : (spiderTree s len s₀).V := .inr ⟨i, ⟨r, hr⟩⟩
  let w : (spiderTree s len s₀).V := spiderPt len i r (by omega)
  have hadj : (spiderTree s len s₀).graph.Adj u w := by
    have := (spiderPt_adj_same (len := len) (i := i) (r₁ := r + 1) (r₂ := r) (by omega) (by omega)).2
      (Or.inr rfl)
    simpa [spiderPt_succ, u, w] using this
  have hrc : ∀ (j : Fin s) (m : ℕ) (hm : m < ℓ' j) (hne : .inr ⟨j, ⟨m, lt_of_lt_of_le hm (hle j)⟩⟩ ≠ u),
      ((spiderTree s len s₀).graph.induce ({u}ᶜ : Set _)).Reachable
        ⟨.inr ⟨j, ⟨m, lt_of_lt_of_le hm (hle j)⟩⟩, hne⟩ ⟨.inl (), Sum.inl_ne_inr⟩ := by
    intro j m
    induction m with
    | zero =>
      intro hm hne
      exact (show ((spiderTree s len s₀).graph.induce ({u}ᶜ : Set _)).Adj
        ⟨.inr ⟨j, ⟨0, lt_of_lt_of_le hm (hle j)⟩⟩, hne⟩ ⟨.inl (), Sum.inl_ne_inr⟩ from rfl).reachable
    | succ m ih =>
      intro hm hne
      have hne' : .inr ⟨j, ⟨m, by have := hle j; omega⟩⟩ ≠ u := by
        intro h; have hs := Sum.inr.inj h
        have hji : j = i := congrArg Sigma.fst hs; subst hji
        have hmr := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs).2)
        simp [ℓ'] at hm; dsimp at hmr; omega
      have hstep : ((spiderTree s len s₀).graph.induce ({u}ᶜ : Set _)).Adj
          ⟨.inr ⟨j, ⟨m + 1, lt_of_lt_of_le hm (hle j)⟩⟩, hne⟩
          ⟨.inr ⟨j, ⟨m, by have := hle j; omega⟩⟩, hne'⟩ := ⟨rfl, Or.inr rfl⟩
      exact hstep.reachable.trans (ih (by omega) hne')
  have hwc : ((spiderTree s len s₀).graph.induce ({u}ᶜ : Set _)).Reachable
      ⟨w, hadj.ne'⟩ ⟨.inl (), Sum.inl_ne_inr⟩ := by
    cases r with
    | zero => exact .refl _
    | succ r => exact hrc i r (by simp [ℓ']) hadj.ne'
  refine branch_eq_of_closed hadj
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by change r < ℓ' i; simp [ℓ']⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      cases r with
      | zero => trivial
      | succ r => change r < ℓ' i; simp [ℓ']⟩) ?_ ?_
  · intro x hx hxu
    rcases x with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩
    · exact hwc.symm
    · exact (hrc j m (Finset.mem_filter.1 hx).2 hxu).trans hwc.symm
  · intro x hx hxu y hxy
    rcases x with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩
    · rcases y with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩
      · exact hxy.elim
      · have hm0 : m = 0 := hxy
        have hpos : 0 < ℓ' j := by
          by_cases hj : j = i
          · subst hj; simp [ℓ']
          · simp only [ℓ', Function.update_of_ne hj]; omega
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [hm0] using hpos⟩
    · have hm' : m < ℓ' j := (Finset.mem_filter.1 hx).2
      rcases y with ⟨⟩ | ⟨j', ⟨m', hm''⟩⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, trivial⟩
      · rcases hxy with ⟨hjj, hstep⟩; dsimp at hjj hstep; subst hjj
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hj : j = i
        · subst hj; simp only [ℓ', Function.update_self] at hm' ⊢
          have hmr : m ≠ r := fun h => hxu (by subst h; rfl)
          omega
        · simp only [ℓ', Function.update_of_ne hj] at hm' ⊢; omega

/-- Splitting the weight of a spider at its centre into the product of its leg path weights. -/
private lemma spiderTree_weight_split (H : Host) {s : ℕ} {len : Fin s → ℕ}
    (hlen : ∀ i, 1 ≤ len i) (s₀ : Bool) (χ : (spiderTree s len s₀).V → H.V) :
    treeWeight H (spiderTree s len s₀) χ =
      H.rho (χ (.inl ())) ^ ((s : ℤ) - 1) *
        ∏ i : Fin s, treeWeight H (pathTree (len i) s₀) (fun t => χ (legPathPt len i t)) := by
  rw [treeWeight_split H (spiderTree s len s₀) (.inl ()) χ, spiderTree_degree_center hlen s₀]
  congr 1
  let mk : Fin s → (spiderTree s len s₀).V := fun i => .inr ⟨i, ⟨0, hlen i⟩⟩
  refine (Finset.prod_nbij
    (fun i : Fin s => (⟨mk i, (SimpleGraph.mem_neighborFinset (spiderTree s len s₀).graph _ _).2 rfl⟩ :
      ↑((spiderTree s len s₀).graph.neighborFinset (.inl ()))))
    (fun _ _ => Finset.mem_attach _ _)
    (fun i₁ _ i₂ _ h => congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val h)))
    (fun w _ => by
      rcases w with ⟨⟨⟩ | ⟨i, ⟨r, hr⟩⟩, hw⟩
      · exact ((SimpleGraph.mem_neighborFinset (spiderTree s len s₀).graph _ _).1 hw).elim
      · have hr0 : r = 0 := (SimpleGraph.mem_neighborFinset (spiderTree s len s₀).graph _ _).1 hw
        subst hr0; exact ⟨i, Finset.mem_univ _, rfl⟩)
    (fun i _ => by
      have hadj : (spiderTree s len s₀).graph.Adj (.inl ()) (mk i) := rfl
      have hbr := spiderTree_branch_center s₀ i (hlen i)
      let e1 := isoImage (T₁ := pathTree (len i) s₀) (T₂ := spiderTree s len s₀)
        (legPathPt len i) (legPathPt_injective len i) (legPathPt_adj_iff len i)
        (legPathPt_side len s₀ i)
      let e2 := BipTree.subIsoOfEq (isSubtree_image (T₁ := pathTree (len i) s₀)
        (T₂ := spiderTree s len s₀) (legPathPt len i) (legPathPt_injective len i)
        (legPathPt_adj_iff len i)) ((spiderTree s len s₀).isSubtree_branch hadj) hbr.symm
      exact (e1.trans e2).treeWeight_comp H (restrictMap _ χ))).symm

private lemma pathTree_twoLeg_weight (H : Host) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (s₀ : Bool)
    (p : Fin (a + b + 1) → H.V) :
    treeWeight H (pathTree (a + b) (pathSide s₀ a)) p =
      H.rho (p ⟨a, by omega⟩) *
        treeWeight H (pathTree a s₀) (fun t => p ⟨a - t.val, by omega⟩) *
        treeWeight H (pathTree b s₀) (fun t => p ⟨a + t.val, by omega⟩) := by
  let len : Fin 2 → ℕ := fun i => if i.val = 0 then a else b
  have hlen : ∀ i : Fin 2, 1 ≤ len i := fun i => by fin_cases i <;> simpa [len]
  have ha' : a ≤ len 0 := by simp [len]
  have hb' : b ≤ len 1 := by simp [len]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let f := twoLegPt len 0 1 a b ha' hb'
  have hsurj : Finset.univ.image f = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩
    · exact ⟨⟨a, by omega⟩, by simp [f, twoLegPt]⟩
    · fin_cases i
      · simp [len] at hr
        exact ⟨⟨a - (r + 1), by omega⟩, by
          simp [f, twoLegPt, show a - (r + 1) ≤ a by omega,
            show a - (a - (r + 1)) = r + 1 by omega, spiderPt_succ]⟩
      · simp [len] at hr
        exact ⟨⟨a + r + 1, by omega⟩, by
          simp [f, twoLegPt, show ¬ a + r + 1 ≤ a by omega,
            show a + r + 1 - a = r + 1 by omega, spiderPt_succ]⟩
  let e1 := twoLegIso len s₀ h01 ha' hb'
  let e2 := BipTree.subIsoOfEq (isSubtree_image (T₁ := pathTree (a + b) (pathSide s₀ a))
    (T₂ := spiderTree 2 len s₀) f (twoLegPt_injective h01 ha' hb')
    (twoLegPt_adj_iff h01 ha' hb')) (spiderTree 2 len s₀).isSubtree_univ hsurj
  let e3 : ((spiderTree 2 len s₀).sub Finset.univ (spiderTree 2 len s₀).isSubtree_univ).Iso
      (spiderTree 2 len s₀) :=
    { toIso := { toEquiv := Equiv.subtypeUnivEquiv Finset.mem_univ, map_rel_iff' := Iff.rfl }
      map_side := fun _ => rfl }
  let e := (e1.trans e2).trans e3
  let χ : (spiderTree 2 len s₀).V → H.V := p ∘ e.toIso.symm
  have hp_eq : p = χ ∘ e.toIso := by funext t; simp [χ]
  have hw := e.treeWeight_comp H χ
  rw [← hp_eq] at hw
  rw [hw, spiderTree_weight_split H hlen s₀ χ, Fin.prod_univ_two]
  have hfe : ∀ t, e.toIso t = f t := fun _ => rfl
  have hc : χ (.inl ()) = p ⟨a, by omega⟩ := by
    dsimp [χ]; congr 1; apply e.toIso.injective; rw [e.toIso.apply_symm_apply, hfe]
    simp [f, twoLegPt]
  have hl0 : (fun t : Fin (len 0 + 1) => χ (legPathPt len 0 t)) =
      fun t => p ⟨a - t.val, by omega⟩ := by
    funext t; dsimp [χ]; congr 1; apply e.toIso.injective; rw [e.toIso.apply_symm_apply, hfe]
    have ht : t.val ≤ a := by have := t.isLt; simp [len] at this; omega
    simp [f, twoLegPt, show a - (a - t.val) = t.val by omega, legPathPt]
  have hl1 : (fun t : Fin (len 1 + 1) => χ (legPathPt len 1 t)) =
      fun t => p ⟨a + t.val, by have := t.isLt; simp [len] at this; omega⟩ := by
    funext t; dsimp [χ]; congr 1; apply e.toIso.injective; rw [e.toIso.apply_symm_apply, hfe]
    rcases t with ⟨tv, htv⟩; cases tv with
    | zero => simp [f, twoLegPt, legPathPt]
    | succ m =>
      simp [f, twoLegPt, show ¬ a + (m + 1) ≤ a by omega,
        show a + (m + 1) - a = m + 1 by omega, legPathPt]
  have h0eq : len 0 = a := by simp [len]
  have h1eq : len 1 = b := by simp [len]
  have hcongr : ∀ {m n : ℕ} (h : m = n) (f : Fin (m + 1) → H.V) (g : Fin (n + 1) → H.V),
      (∀ t : Fin (m + 1), f t = g ⟨t.val, by omega⟩) →
      treeWeight H (pathTree m s₀) f = treeWeight H (pathTree n s₀) g := by
    intro m n h; subst h; intro f g hfg; congr 1; exact funext hfg
  have hrew0 : treeWeight H (pathTree (len 0) s₀) (fun t => χ (legPathPt len 0 t)) =
      treeWeight H (pathTree a s₀) (fun t => p ⟨a - t.val, by omega⟩) :=
    hcongr h0eq _ _ (fun t => congrFun hl0 t)
  have hrew1 : treeWeight H (pathTree (len 1) s₀) (fun t => χ (legPathPt len 1 t)) =
      treeWeight H (pathTree b s₀) (fun t => p ⟨a + t.val, by omega⟩) :=
    hcongr h1eq _ _ (fun t => congrFun hl1 t)
  rw [hc, hrew0, hrew1]; norm_num; ring

private lemma spiderTree_weight_twoLeg_le (H : Host) {s : ℕ} {ℓ : Fin s → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂)
    (χ : (spiderTree s ℓ false).V → H.V) :
    treeWeight H (spiderTree s ℓ false) χ ≤
      treeWeight H (pathTree (ℓ i₁ + ℓ i₂) (pathSide false (ℓ i₁)))
          (fun t => χ (twoLegPt ℓ i₁ i₂ (ℓ i₁) (ℓ i₂) le_rfl le_rfl t)) *
        ∏ ν ∈ (Finset.univ.erase i₁).erase i₂,
          treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t)) := by
  have hs : 2 ≤ s := by
    have : 1 < s := by simpa using Fintype.one_lt_card_iff.2 ⟨i₁, i₂, hne⟩
    omega
  rw [spiderTree_weight_split H hℓ false χ]
  have h2l := pathTree_twoLeg_weight H (hℓ i₁) (hℓ i₂) false
    (fun t => χ (twoLegPt ℓ i₁ i₂ (ℓ i₁) (ℓ i₂) le_rfl le_rfl t))
  have hc : twoLegPt ℓ i₁ i₂ (ℓ i₁) (ℓ i₂) le_rfl le_rfl ⟨ℓ i₁, by omega⟩ = .inl () := by
    simp [twoLegPt]
  have hl1 : ∀ t : Fin (ℓ i₁ + 1),
      twoLegPt ℓ i₁ i₂ (ℓ i₁) (ℓ i₂) le_rfl le_rfl ⟨ℓ i₁ - t.val, by omega⟩ =
      legPathPt ℓ i₁ t := by
    intro t; have := t.isLt
    simp [twoLegPt, show ℓ i₁ - t.val ≤ ℓ i₁ by omega,
      show ℓ i₁ - (ℓ i₁ - t.val) = t.val by omega, legPathPt]
  have hl2 : ∀ t : Fin (ℓ i₂ + 1),
      twoLegPt ℓ i₁ i₂ (ℓ i₁) (ℓ i₂) le_rfl le_rfl ⟨ℓ i₁ + t.val, by omega⟩ =
      legPathPt ℓ i₂ t := by
    rintro ⟨m, hm⟩; cases m with
    | zero => simp [twoLegPt, legPathPt]
    | succ m =>
      simp [twoLegPt, show ¬ ℓ i₁ + (m + 1) ≤ ℓ i₁ by omega,
        show ℓ i₁ + (m + 1) - ℓ i₁ = m + 1 by omega, legPathPt]
  simp only [hc, hl1, hl2] at h2l
  have hprod : ∏ ν : Fin s, treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t)) =
      treeWeight H (pathTree (ℓ i₁) false) (fun t => χ (legPathPt ℓ i₁ t)) *
      treeWeight H (pathTree (ℓ i₂) false) (fun t => χ (legPathPt ℓ i₂ t)) *
      ∏ ν ∈ (Finset.univ.erase i₁).erase i₂,
        treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩), mul_assoc]
  rw [hprod, h2l]
  have hrho : H.rho (χ (.inl ())) ^ ((s : ℤ) - 1) ≤ H.rho (χ (.inl ())) := by
    rw [show (s : ℤ) - 1 = ((s - 2 : ℕ) : ℤ) + 1 by omega, zpow_add_one₀ (H.rho_ne_zero _),
      zpow_natCast]
    exact mul_le_of_le_one_left (H.rho_nonneg _) (pow_le_one₀ (H.rho_nonneg _) (H.rho_le_one _))
  have hnn : 0 ≤ treeWeight H (pathTree (ℓ i₁) false) (fun t => χ (legPathPt ℓ i₁ t)) *
      treeWeight H (pathTree (ℓ i₂) false) (fun t => χ (legPathPt ℓ i₂ t)) *
      ∏ ν ∈ (Finset.univ.erase i₁).erase i₂,
        treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t)) := by
    refine mul_nonneg (mul_nonneg (treeWeight_nonneg _ _ _) (treeWeight_nonneg _ _ _))
      (Finset.prod_nonneg fun _ _ => treeWeight_nonneg _ _ _)
  calc H.rho (χ (.inl ())) ^ ((s : ℤ) - 1) *
        (treeWeight H (pathTree (ℓ i₁) false) (fun t => χ (legPathPt ℓ i₁ t)) *
          treeWeight H (pathTree (ℓ i₂) false) (fun t => χ (legPathPt ℓ i₂ t)) *
          ∏ ν ∈ (Finset.univ.erase i₁).erase i₂,
            treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t)))
      ≤ H.rho (χ (.inl ())) *
        (treeWeight H (pathTree (ℓ i₁) false) (fun t => χ (legPathPt ℓ i₁ t)) *
          treeWeight H (pathTree (ℓ i₂) false) (fun t => χ (legPathPt ℓ i₂ t)) *
          ∏ ν ∈ (Finset.univ.erase i₁).erase i₂,
            treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t))) :=
          mul_le_mul_of_nonneg_right hrho hnn
    _ = _ := by ring

/-- The initial family `S₀` of copies of `spiderTree s (fun _ => L) false` in which every
`L`-edge path through the centre along two distinct legs (and hence every subpath of length
`1 ≤ j ≤ L`) is retained. -/
noncomputable def spiderInitFam (H : Host) (s L η : ℕ) :
    Finset ((spiderTree s (fun _ => L) false).V → H.V) := by
  classical
  exact (sideHomFinset H (spiderTree s (fun _ => L) false)).filter fun φ =>
    Function.Injective φ ∧
      ∀ (i₁ i₂ : Fin s) (_hne : i₁ ≠ i₂) (a : ℕ) (ha : a ≤ L),
        (fun t : Fin (L + 1) =>
          φ (twoLegPt (fun _ => L) i₁ i₂ a (L - a) ha (Nat.sub_le L a) ⟨t.val, by omega⟩)) ∈
          retainedPaths H η L (pathSide false a)

private lemma spiderInitFam_twoLeg {H : Host} {s L η : ℕ}
    {φ : (spiderTree s (fun _ => L) false).V → H.V} (hφ : φ ∈ spiderInitFam H s L η)
    {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂) {a b : ℕ} (hab : 1 ≤ a + b) (hL : a + b ≤ L) :
    (fun t : Fin (a + b + 1) =>
      φ (twoLegPt (fun _ => L) i₁ i₂ a b (by omega) (by omega) t)) ∈
      retainedPaths H η (a + b) (pathSide false a) := by
  classical
  have hret := (Finset.mem_filter.1 hφ).2.2 i₁ i₂ hne a (by omega)
  have hsub := retainedPaths_subpath (j := L) (j' := a + b) (a := 0) hab (by omega) hret
  rw [pathSide_zero] at hsub
  have heq : (fun t : Fin (a + b + 1) =>
      φ (twoLegPt (fun _ => L) i₁ i₂ a b (by omega) (by omega) t)) =
      subpathMap L (a + b) 0 (by omega) (fun t : Fin (L + 1) =>
        φ (twoLegPt (fun _ => L) i₁ i₂ a (L - a) (by omega) (Nat.sub_le L a) ⟨t.val, by omega⟩)) := by
    funext t; simp only [subpathMap, Nat.zero_add, twoLegPt]
  rwa [heq]

private lemma spiderInitFam_leg {H : Host} {s L η : ℕ} (hs : 2 ≤ s)
    {φ : (spiderTree s (fun _ => L) false).V → H.V} (hφ : φ ∈ spiderInitFam H s L η)
    (i : Fin s) {r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ L) :
    (fun t : Fin (r + 1) => φ (spiderPt (fun _ => L) i t.val (by omega))) ∈
      retainedPaths H η r false := by
  have ⟨j, hji⟩ : ∃ j : Fin s, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by subst h0; intro h; have := congrArg Fin.val h; simp at this⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  have h2 := spiderInitFam_twoLeg hφ hji (a := 0) (b := r) (by omega) (by omega)
  rw [pathSide_zero] at h2
  have hcongr : ∀ {m n : ℕ} (h : m = n) (f : Fin (m + 1) → H.V) (g : Fin (n + 1) → H.V),
      (∀ t : Fin (m + 1), f t = g ⟨t.val, by omega⟩) →
      f ∈ retainedPaths H η m false → g ∈ retainedPaths H η n false := by
    intro m n h; subst h; intro f g hfg hf; rwa [show g = f from (funext hfg).symm]
  refine hcongr (Nat.zero_add r) _ _ (fun t => ?_) h2
  simp only [twoLegPt]
  split_ifs with ht
  · have ht0 : t.val = 0 := by omega
    simp [spiderPt, ht0]
  · simp [spiderPt, show t.val ≠ 0 by omega]

/-- Upper bound on the excluded probability `1 - w(S₀) / Z_T` from Section 5. -/
lemma spiderInitFam_compl_le (H : Host) {s k h η u v : ℕ}
    (hk : 1 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hη_str : h * (2 * k) + 2 * k + 1 ≤ η) (hη_rob : 2 * (2 * k) ^ 2 ≤ η)
    (hfree : ∀ A B : Finset H.V, A.card = u → B.card = v → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ (linkedGraph H.graph (2 * k) h).Adj x y)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : ((u + v).choose 2 : ℝ) / H.b ≤ δ ^ (u * v)) :
    famWeight H (spiderTree s (fun _ => 2 * k) false)
        (sideHomFinset H (spiderTree s (fun _ => 2 * k) false) \ spiderInitFam H s (2 * k) η) /
      treeNorm H (spiderTree s (fun _ => 2 * k) false) ≤
      ((Fintype.card (spiderTree s (fun _ => 2 * k) false).V).choose 2 : ℝ) / H.b +
        (s * s * (2 * k + 1) : ℝ) * ((2 * k + 1) * (2 * k + 1) : ℝ) *
          (2 * maxPathExtPairs (2 * k) * (η : ℝ) / H.b + δ) := by
  classical
  let L := 2 * k
  let T := spiderTree s (fun _ => L) false
  let idx := ((Finset.univ : Finset (Fin s)) ×ˢ (Finset.univ : Finset (Fin s))) ×ˢ Finset.range (L + 1)
  let ev : (Fin s × Fin s) × ℕ → Finset (T.V → H.V) := fun p =>
    if h : p.1.1 ≠ p.1.2 ∧ p.2 ≤ L then
      (sideHomFinset H T).filter fun φ =>
        Function.Injective φ ∧
          (fun t : Fin (L + 1) =>
            φ (twoLegPt (fun _ => L) p.1.1 p.1.2 p.2 (L - p.2) h.2 (Nat.sub_le L p.2)
              ⟨t.val, by omega⟩)) ∉ retainedPaths H η L (pathSide false p.2)
    else ∅
  have hcov : sideHomFinset H T \ spiderInitFam H s L η ⊆
      ((sideHomFinset H T).filter fun φ => ¬ Function.Injective φ) ∪ idx.biUnion ev := by
    intro φ hφ
    rcases Finset.mem_sdiff.1 hφ with ⟨hφs, hnot⟩
    rw [Finset.mem_union]
    by_cases hinj : Function.Injective φ
    · right
      have hnot' : ¬ ∀ (i₁ i₂ : Fin s) (_hne : i₁ ≠ i₂) (a : ℕ) (ha : a ≤ L),
          (fun t : Fin (L + 1) =>
            φ (twoLegPt (fun _ => L) i₁ i₂ a (L - a) ha (Nat.sub_le L a) ⟨t.val, by omega⟩)) ∈
            retainedPaths H η L (pathSide false a) := fun h =>
        hnot (Finset.mem_filter.2 ⟨hφs, hinj, h⟩)
      push Not at hnot'
      obtain ⟨i₁, i₂, hne, a, ha, hnr⟩ := hnot'
      refine Finset.mem_biUnion.2 ⟨((i₁, i₂), a), ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Finset.mem_range.2 (by omega)⟩
      · dsimp only [ev]
        split_ifs with h
        · exact Finset.mem_filter.2 ⟨hφs, hinj, hnr⟩
        · exact (h ⟨hne, ha⟩).elim
    · left; exact Finset.mem_filter.2 ⟨hφs, hinj⟩
  let M : ℝ := ((L + 1) * (L + 1) : ℝ) * (2 * maxPathExtPairs L * (η : ℝ) / H.b + δ)
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ maxPathExtPairs L := Finset.sum_nonneg fun _ _ => by positivity
    have : 0 ≤ H.b := H.hb.le
    dsimp [M]; positivity
  have hterm : ∀ p ∈ idx, famWeight H T (ev p) / treeNorm H T ≤ M := by
    rintro ⟨⟨i₁, i₂⟩, a⟩ _
    dsimp only [ev]
    split_ifs with h
    · rcases h with ⟨hne, ha⟩
      let f : Fin (L + 1) → T.V := fun t =>
        twoLegPt (fun _ => L) i₁ i₂ a (L - a) ha (Nat.sub_le L a) ⟨t.val, by omega⟩
      have hf_inj : Function.Injective f := fun x y hxy => by
        have := twoLegPt_injective hne ha (Nat.sub_le L a) hxy
        exact Fin.ext (by simpa using congrArg Fin.val this)
      have hf_adj : ∀ x y, T.graph.Adj (f x) (f y) ↔ (pathTree L (pathSide false a)).graph.Adj x y := by
        intro x y; exact twoLegPt_adj_iff hne ha (Nat.sub_le L a) _ _
      have hf_side : ∀ x, T.side (f x) = (pathTree L (pathSide false a)).side x := by
        intro x; exact twoLegPt_side (fun _ => L) false i₁ i₂ ha (Nat.sub_le L a) _
      let e := isoImage (T₁ := pathTree L (pathSide false a)) (T₂ := T) f hf_inj hf_adj hf_side
      exact famWeight_not_retained_embedded_le H
        (isSubtree_image (T₁ := pathTree L (pathSide false a)) (T₂ := T) f hf_inj hf_adj) e
        hk hu hv (by omega) le_rfl hη_str hη_rob hfree hδ_nn hδ
    · simp [famWeight, hM_nn]
  have hcard : (idx.card : ℝ) = (s * s * (L + 1) : ℝ) := by
    simp [idx, Nat.cast_mul, Nat.cast_add]
  calc famWeight H T (sideHomFinset H T \ spiderInitFam H s L η) / treeNorm H T
      ≤ famWeight H T (((sideHomFinset H T).filter fun φ => ¬ Function.Injective φ) ∪
          idx.biUnion ev) / treeNorm H T :=
          div_le_div_of_nonneg_right (famWeight_mono hcov) (treeNorm_pos H T).le
    _ ≤ famWeight H T ((sideHomFinset H T).filter fun φ => ¬ Function.Injective φ) / treeNorm H T +
          famWeight H T (idx.biUnion ev) / treeNorm H T := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (famWeight_union_le' H T _ _) (treeNorm_pos H T).le
    _ ≤ ((Fintype.card T.V).choose 2 : ℝ) / H.b + (idx.card : ℝ) * M := by
          refine add_le_add (famWeight_not_inj_of_filter_le H T) ?_
          calc famWeight H T (idx.biUnion ev) / treeNorm H T
              ≤ (∑ p ∈ idx, famWeight H T (ev p)) / treeNorm H T :=
                  div_le_div_of_nonneg_right (famWeight_biUnion_le' H T idx ev) (treeNorm_pos H T).le
            _ = ∑ p ∈ idx, famWeight H T (ev p) / treeNorm H T := Finset.sum_div _ _ _
            _ ≤ ∑ _p ∈ idx, M := Finset.sum_le_sum hterm
            _ = (idx.card : ℝ) * M := by simp
    _ = ((Fintype.card (spiderTree s (fun _ => 2 * k) false).V).choose 2 : ℝ) / H.b +
          (s * s * (2 * k + 1) : ℝ) * ((2 * k + 1) * (2 * k + 1) : ℝ) *
            (2 * maxPathExtPairs (2 * k) * (η : ℝ) / H.b + δ) := by
          rw [hcard]; dsimp only [T, L, M]; push_cast; ring

/-! ## Section 4: Spider deletion process (Section 6.1) -/

/-- The finite set of spider leg-length vectors `ℓ ∈ {1, ..., L}^s`. -/
def validLens (s L : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ : Fin s => Finset.Icc 1 L

private lemma mem_validLens {s L : ℕ} {ℓ : Fin s → ℕ} :
    ℓ ∈ validLens s L ↔ ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L := by
  simp [validLens]

private lemma card_validLens_pos {s L : ℕ} (hL : 1 ≤ L) : 0 < (validLens s L).card :=
  Finset.card_pos.2 ⟨fun _ => L, mem_validLens.2 fun _ => ⟨hL, le_rfl⟩⟩

/-- All valid leg-length vectors sorted in nondecreasing order of total edge count `∑ i, ℓ i`. -/
noncomputable def lensList (s L : ℕ) : List (Fin s → ℕ) :=
  (validLens s L).toList.mergeSort (fun a b => decide (∑ i : Fin s, a i ≤ ∑ i : Fin s, b i))

private lemma mem_lensList {s L : ℕ} {ℓ : Fin s → ℕ} :
    ℓ ∈ lensList s L ↔ ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L := by
  simp [lensList, List.mem_mergeSort, Finset.mem_toList, mem_validLens]

private lemma nodup_lensList (s L : ℕ) : (lensList s L).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

private lemma pairwise_lensList (s L : ℕ) :
    (lensList s L).Pairwise (fun a b => ∑ i : Fin s, a i ≤ ∑ i : Fin s, b i) := by
  have hp := List.pairwise_mergeSort
    (le := fun a b : Fin s → ℕ => decide (∑ i : Fin s, a i ≤ ∑ i : Fin s, b i))
    (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b => by
      rcases le_total (∑ i : Fin s, a i) (∑ i : Fin s, b i) with h | h
      · exact Bool.or_eq_true_iff.2 (Or.inl (decide_eq_true h))
      · exact Bool.or_eq_true_iff.2 (Or.inr (decide_eq_true h)))
    (validLens s L).toList
  exact hp.imp of_decide_eq_true

private lemma idxOf_lt_of_sum_lt {s L : ℕ} {ℓ₁ ℓ₂ : Fin s → ℕ}
    (h₁ : ℓ₁ ∈ lensList s L) (h₂ : ℓ₂ ∈ lensList s L)
    (hsum : ∑ i : Fin s, ℓ₁ i < ∑ i : Fin s, ℓ₂ i) :
    (lensList s L).idxOf ℓ₁ < (lensList s L).idxOf ℓ₂ := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hi1 := List.idxOf_lt_length_iff.2 h₁
    have hi2 := List.idxOf_lt_length_iff.2 h₂
    have : ℓ₁ = ℓ₂ := by
      rw [← List.getElem_idxOf hi1, ← List.getElem_idxOf hi2]
      simp only [heq]
    rw [this] at hsum; exact lt_irrefl _ hsum
  · have hp := List.pairwise_iff_getElem.1 (pairwise_lensList s L)
      ((lensList s L).idxOf ℓ₂) ((lensList s L).idxOf ℓ₁)
      (List.idxOf_lt_length_iff.2 h₂) (List.idxOf_lt_length_iff.2 h₁) hlt
    rw [List.getElem_idxOf, List.getElem_idxOf] at hp
    omega

private lemma length_lensList (s L : ℕ) : (lensList s L).length = (validLens s L).card := by
  simp [lensList]

/-- Heavy leaf classes in the projection of `S` onto `spiderTree s ℓ false`. -/
noncomputable def heavySpiderProj (H : Host) (s η : ℕ) (ℓ : Fin s → ℕ) {L : ℕ}
    (hℓ : ∀ i, ℓ i ≤ L) (S : Finset ((spiderTree s (fun _ => L) false).V → H.V)) :
    Finset ((spiderTree s ℓ false).V → H.V) := by
  classical
  let P := S.image (spiderPrefixMap hℓ)
  exact P.filter fun ψ => IsHeavy H (spiderTree s ℓ false) η P ((spiderTree s ℓ false).leafVec ψ)

/-- Surviving full spider copies after processing the first `n` vectors of `lensList s L`. -/
noncomputable def spiderSurv (H : Host) {s L : ℕ} (η : ℕ)
    (S₀ : Finset ((spiderTree s (fun _ => L) false).V → H.V)) :
    ℕ → Finset ((spiderTree s (fun _ => L) false).V → H.V)
  | 0 => S₀
  | n + 1 => by
    classical
    let S := spiderSurv H η S₀ n
    exact if h : n < (lensList s L).length then
      let ℓ := (lensList s L)[n]
      let hℓ : ∀ i, ℓ i ≤ L := fun i => (mem_lensList.1 (List.getElem_mem h) i).2
      S.filter fun φ => spiderPrefixMap hℓ φ ∉ heavySpiderProj H s η ℓ hℓ S
    else S

private lemma spiderSurv_mono (H : Host) {s L : ℕ} (η : ℕ)
    (S₀ : Finset ((spiderTree s (fun _ => L) false).V → H.V)) :
    ∀ {m n : ℕ}, m ≤ n → spiderSurv H η S₀ n ⊆ spiderSurv H η S₀ m := by
  intro m n hmn
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine Finset.Subset.trans ?_ ih
    classical
    dsimp [spiderSurv]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.refl _

private lemma spiderSurv_light_after (H : Host) {s L : ℕ} {η : ℕ} (hη : 1 ≤ η)
    (S₀ : Finset ((spiderTree s (fun _ => L) false).V → H.V))
    {ℓ : Fin s → ℕ} (hℓm : ℓ ∈ lensList s L)
    (hℓ : ∀ i, ℓ i ≤ L) {n : ℕ} (hn : (lensList s L).idxOf ℓ + 1 ≤ n)
    (y : (spiderTree s ℓ false).Leaf → H.V) :
    IsLight H (spiderTree s ℓ false) η ((spiderSurv H η S₀ n).image (spiderPrefixMap hℓ)) y := by
  classical
  set k := (lensList s L).idxOf ℓ
  have hkl : k < (lensList s L).length := List.idxOf_lt_length_iff.2 hℓm
  have hk_eq : (lensList s L)[k] = ℓ := List.getElem_idxOf hkl
  have hsub_n : spiderSurv H η S₀ n ⊆ spiderSurv H η S₀ (k + 1) := spiderSurv_mono H η S₀ hn
  refine isLight_mono (Finset.image_subset_image hsub_n) ?_
  have hstep : spiderSurv H η S₀ (k + 1) = (spiderSurv H η S₀ k).filter fun φ =>
      spiderPrefixMap hℓ φ ∉ heavySpiderProj H s η ℓ hℓ (spiderSurv H η S₀ k) := by
    dsimp [spiderSurv]; simp only [hkl, ↓reduceDIte]
    ext φ; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    generalize_proofs hp1
    revert hp1; rw [hk_eq]; intro _; rfl
  let P := (spiderSurv H η S₀ k).image (spiderPrefixMap hℓ)
  let P' := (spiderSurv H η S₀ (k + 1)).image (spiderPrefixMap hℓ)
  rcases ((spiderTree s ℓ false).leafClass P' y).eq_empty_or_nonempty with hemp | ⟨ψ, hψ⟩
  · dsimp [IsLight]; rw [hemp, famWeight, Finset.sum_empty]
    dsimp [threshold]; positivity
  · rcases Finset.mem_filter.1 hψ with ⟨hψP', hψy⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψP'
    rw [hstep] at hφ
    rcases Finset.mem_filter.1 hφ with ⟨hφk, hnh⟩
    have hnot : ¬ IsHeavy H (spiderTree s ℓ false) η P y := by
      intro hh
      apply hnh
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hφk, hψy.symm ▸ hh⟩
    dsimp [IsHeavy] at hnot; push Not at hnot
    exact isLight_mono (Finset.image_subset_image (hstep ▸ Finset.filter_subset _ _)) hnot

private lemma heavySpiderProj_eq_empty_of_short (H : Host) {s L η : ℕ} (hs : 2 ≤ s) (hη : 2 ≤ η)
    {ℓ : Fin s → ℕ} (hℓ1 : ∀ i, 1 ≤ ℓ i) (hℓL : ∀ i, ℓ i ≤ L)
    {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂) (hshort : ℓ i₁ + ℓ i₂ ≤ L)
    {S : Finset ((spiderTree s (fun _ => L) false).V → H.V)} (hS : S ⊆ spiderInitFam H s L η) :
    heavySpiderProj H s η ℓ hℓL S = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ψ hψ
  let P := S.image (spiderPrefixMap hℓL)
  let Tℓ := spiderTree s ℓ false
  rcases Finset.mem_filter.1 hψ with ⟨_, hheavy⟩
  dsimp [IsHeavy] at hheavy
  have hlt : famWeight H Tℓ (Tℓ.leafClass P (Tℓ.leafVec ψ)) < threshold η Tℓ.edges := by
    let y := Tℓ.leafVec ψ
    let lf : Fin s → Tℓ.Leaf := fun i =>
      ⟨spiderLeaf ℓ hℓ1 i, (spiderTree_isLeaf_iff hs hℓ1 false _).2 ⟨i, rfl⟩⟩
    let q := ℓ i₁ + ℓ i₂
    let s1 := pathSide false (ℓ i₁)
    let Tq := pathTree q s1
    have hq1 : 1 ≤ q := by have := hℓ1 i₁; omega
    let yq : Tq.Leaf → H.V := fun u => if u.1.val = 0 then y (lf i₁) else y (lf i₂)
    let A0 := Tq.leafClass (retainedPaths H η q s1) yq
    let rem : Finset (Fin s) := (Finset.univ.erase i₁).erase i₂
    let B : (c : H.V) → (ν : rem) → Finset (Fin (ℓ ν.1 + 1) → H.V) := fun c ν =>
      (pathTree (ℓ ν.1) false).leafClass (retainedPaths H η (ℓ ν.1) false)
        (fun u => if u.1.val = 0 then c else y (lf ν.1))
    let enc0 : (Tℓ.V → H.V) → (Fin (q + 1) → H.V) :=
      fun χ t => χ (twoLegPt ℓ i₁ i₂ (ℓ i₁) (ℓ i₂) le_rfl le_rfl t)
    let enc1 : (Tℓ.V → H.V) → ((ν : rem) → Fin (ℓ ν.1 + 1) → H.V) :=
      fun χ ν t => χ (legPathPt ℓ ν.1 t)
    have hmem0 : ∀ χ ∈ Tℓ.leafClass P y, enc0 χ ∈ A0 := by
      intro χ hχ
      rcases Finset.mem_filter.1 hχ with ⟨hχP, hχy⟩
      obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.1 hχP
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · have hret := spiderInitFam_twoLeg (hS hφS) hne hq1 hshort
        convert hret using 1
        funext t; simp only [enc0, spiderPrefixMap, Function.comp_apply, twoLegPt]
        split_ifs <;> simp [spiderPt, spiderPrefixInc] <;> split_ifs <;> rfl
      · funext u
        have hu := (pathTree_isLeaf_iff hq1 s1 u.1).1 u.2
        dsimp [BipTree.leafVec, enc0, yq]
        rcases hu with h0 | hq
        · simp only [h0, ↓reduceIte, twoLegPt, Nat.zero_le, ↓reduceDIte, Nat.sub_zero,
            spiderPt_len ℓ hℓ1 i₁]
          exact congrFun hχy (lf i₁)
        · simp only [hq, show q ≠ 0 by omega, ↓reduceIte, twoLegPt,
            show ¬ q ≤ ℓ i₁ by have := hℓ1 i₂; omega, ↓reduceDIte,
            show q - ℓ i₁ = ℓ i₂ by omega, spiderPt_len ℓ hℓ1 i₂]
          exact congrFun hχy (lf i₂)
    have hmem1 : ∀ χ ∈ Tℓ.leafClass P y, enc1 χ ∈ Fintype.piFinset (B (enc0 χ ⟨ℓ i₁, by omega⟩)) := by
      intro χ hχ
      rcases Finset.mem_filter.1 hχ with ⟨hχP, hχy⟩
      obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.1 hχP
      rw [Fintype.mem_piFinset]
      intro ν
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · have hret := spiderInitFam_leg hs (hS hφS) ν.1 (hℓ1 ν.1) (hℓL ν.1)
        convert hret using 1
        funext t; simp only [enc1, spiderPrefixMap, Function.comp_apply, legPathPt, spiderPt]
        split_ifs <;> rfl
      · funext u
        have hu := (pathTree_isLeaf_iff (hℓ1 ν.1) false u.1).1 u.2
        dsimp [BipTree.leafVec, enc1, enc0]
        rcases hu with h0 | hl
        · simp [h0, legPathPt, twoLegPt]
        · have hlne : ℓ ν.1 ≠ 0 := by have := hℓ1 ν.1; omega
          simp only [hl, hlne, ↓reduceIte, legPathPt, spiderPt_len ℓ hℓ1 ν.1]
          exact congrFun hχy (lf ν.1)
    have hinj : ∀ χ₁ χ₂, enc0 χ₁ = enc0 χ₂ → enc1 χ₁ = enc1 χ₂ → χ₁ = χ₂ := by
      intro χ₁ χ₂ h0 h1
      funext x
      rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩
      · have := congrFun h0 ⟨ℓ i₁, by omega⟩
        simpa [enc0, twoLegPt] using this
      · by_cases hi1 : i = i₁
        · subst hi1
          have := congrFun h0 ⟨ℓ i - (r + 1), by dsimp [q]; omega⟩
          simpa [enc0, twoLegPt, show ℓ i - (r + 1) ≤ ℓ i by omega,
            show ℓ i - (ℓ i - (r + 1)) = r + 1 by omega, spiderPt_succ] using this
        · by_cases hi2 : i = i₂
          · subst hi2
            have := congrFun h0 ⟨ℓ i₁ + r + 1, by dsimp [q]; omega⟩
            simpa [enc0, twoLegPt, show ¬ ℓ i₁ + r + 1 ≤ ℓ i₁ by omega,
              show ℓ i₁ + r + 1 - ℓ i₁ = r + 1 by omega, spiderPt_succ] using this
          · have hrem : i ∈ rem := Finset.mem_erase.2 ⟨hi2, Finset.mem_erase.2 ⟨hi1, Finset.mem_univ _⟩⟩
            have := congrFun (congrFun h1 ⟨i, hrem⟩) ⟨r + 1, Nat.succ_lt_succ hr⟩
            simpa [enc1, legPathPt, spiderPt_succ] using this
    have hfib : famWeight H Tℓ (Tℓ.leafClass P y) =
        ∑ p0 ∈ A0, ∑ χ ∈ (Tℓ.leafClass P y).filter (fun χ => enc0 χ = p0), treeWeight H Tℓ χ := by
      rw [famWeight, ← Finset.sum_fiberwise_of_maps_to hmem0]
    have hprod_le_nn : ∀ {ι : Type} (s' : Finset ι) (f g : ι → ℝ),
        (∀ x ∈ s', 0 ≤ f x) → (∀ x ∈ s', f x ≤ g x) → ∏ x ∈ s', f x ≤ ∏ x ∈ s', g x := by
      intro ι s' f g hf hfg
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert a s'' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
            (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))
    have hinner : ∀ p0 ∈ A0,
        ∑ χ ∈ (Tℓ.leafClass P y).filter (fun χ => enc0 χ = p0), treeWeight H Tℓ χ ≤
          treeWeight H Tq p0 * ∏ ν ∈ rem, threshold η (ℓ ν) := by
      intro p0 _
      let C0 := (Tℓ.leafClass P y).filter (fun χ => enc0 χ = p0)
      calc ∑ χ ∈ C0, treeWeight H Tℓ χ
          ≤ ∑ χ ∈ C0, treeWeight H Tq p0 *
              ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (enc1 χ ν) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            rcases Finset.mem_filter.1 hχ with ⟨_, hp0⟩
            have hw := spiderTree_weight_twoLeg_le H hℓ1 hne χ
            have hcs : ∏ ν ∈ rem, treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t)) =
                ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (enc1 χ ν) :=
              (Finset.prod_coe_sort rem fun ν =>
                treeWeight H (pathTree (ℓ ν) false) (fun t => χ (legPathPt ℓ ν t))).symm
            change treeWeight H Tℓ χ ≤ _ at hw
            change _ = p0 at hp0
            rw [hcs] at hw; dsimp only [enc0] at hp0; rw [hp0] at hw; exact hw
        _ = treeWeight H Tq p0 * ∑ χ ∈ C0,
              ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (enc1 χ ν) := by
            rw [Finset.mul_sum]
        _ = treeWeight H Tq p0 * ∑ g ∈ C0.image enc1,
              ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (g ν) := by
            congr 1; symm
            exact Finset.sum_image (f := fun g : (ν : rem) → Fin (ℓ ν.1 + 1) → H.V =>
              ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (g ν))
              fun χ₁ h₁ χ₂ h₂ heq =>
                hinj χ₁ χ₂ ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm) heq
        _ ≤ treeWeight H Tq p0 * ∑ g ∈ Fintype.piFinset (B (p0 ⟨ℓ i₁, by omega⟩)),
              ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (g ν) := by
            refine mul_le_mul_of_nonneg_left ?_ (treeWeight_nonneg _ _ _)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => treeWeight_nonneg _ _ _)
            intro g hg
            obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hg
            rcases Finset.mem_filter.1 hχ with ⟨hχc, hp0⟩
            exact hp0 ▸ hmem1 χ hχc
        _ = treeWeight H Tq p0 * ∏ ν : rem,
              famWeight H (pathTree (ℓ ν.1) false) (B (p0 ⟨ℓ i₁, by omega⟩) ν) := by
            congr 1
            let Bs := fun ν : rem => B (p0 ⟨ℓ i₁, by omega⟩) ν
            have hps : ∑ g ∈ Fintype.piFinset Bs,
                ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (g ν) =
                ∑ g : (ν : rem) → ↑(Bs ν),
                  ∏ ν : rem, treeWeight H (pathTree (ℓ ν.1) false) (g ν).1 :=
              (Finset.sum_bij (fun (g : (ν : rem) → ↑(Bs ν)) _ ν => (g ν).1)
                (fun g _ => Fintype.mem_piFinset.2 fun ν => (g ν).2)
                (fun g₁ _ g₂ _ h => funext fun ν => Subtype.ext (congrFun h ν))
                (fun g hg => ⟨fun ν => ⟨g ν, Fintype.mem_piFinset.1 hg ν⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)).symm
            rw [hps, ← Fintype.prod_sum (fun ν (x : Bs ν) => treeWeight H (pathTree (ℓ ν.1) false) x.1)]
            refine Finset.prod_congr rfl fun ν _ => ?_
            exact Finset.sum_coe_sort (Bs ν) (fun f => treeWeight H (pathTree (ℓ ν.1) false) f)
        _ ≤ treeWeight H Tq p0 * ∏ ν : rem, threshold η (ℓ ν.1) := by
            refine mul_le_mul_of_nonneg_left ?_ (treeWeight_nonneg _ _ _)
            refine hprod_le_nn Finset.univ _ _ (fun ν _ => famWeight_nonneg _ _ _) (fun ν _ => ?_)
            have hl := retainedPaths_light H (hℓ1 ν.1) hη false
              (fun u => if u.1.val = 0 then p0 ⟨ℓ i₁, by omega⟩ else y (lf ν.1))
            simpa [B, IsLight, pathTree_edges] using hl.le
        _ = treeWeight H Tq p0 * ∏ ν ∈ rem, threshold η (ℓ ν) := by
            congr 1; exact Finset.prod_coe_sort rem fun ν => threshold η (ℓ ν)
    have hprod_pos : 0 < ∏ ν ∈ rem, threshold η (ℓ ν) :=
      Finset.prod_pos fun ν _ => by dsimp [threshold]; positivity
    have hA0_lt : famWeight H Tq A0 < threshold η q := by
      simpa [IsLight, Tq, pathTree_edges] using retainedPaths_light H hq1 hη s1 yq
    have hexp : q ^ 2 + ∑ ν ∈ rem, (ℓ ν) ^ 2 ≤ (∑ ν : Fin s, ℓ ν) ^ 2 := by
      have hsum_rem : q + ∑ ν ∈ rem, ℓ ν = ∑ ν : Fin s, ℓ ν := by
        have h1 := Finset.add_sum_erase Finset.univ ℓ (Finset.mem_univ i₁)
        have h2 := Finset.add_sum_erase (Finset.univ.erase i₁) ℓ
          (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩)
        dsimp [rem, q]; omega
      have hsq := sum_sq_le_sq_sum_nat rem ℓ
      rw [← hsum_rem, add_sq q (∑ ν ∈ rem, ℓ ν)]
      exact (Nat.add_le_add_left hsq (q ^ 2)).trans
        (Nat.add_le_add_right (Nat.le_add_right (q ^ 2) _) _)
    have hthr_le : threshold η q * ∏ ν ∈ rem, threshold η (ℓ ν) ≤ threshold η Tℓ.edges := by
      dsimp [threshold]
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, show Tℓ.edges = ∑ ν : Fin s, ℓ ν from spiderTree_edges _ _ _]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ η)) hexp
    calc famWeight H Tℓ (Tℓ.leafClass P y)
        ≤ ∑ p0 ∈ A0, treeWeight H Tq p0 * ∏ ν ∈ rem, threshold η (ℓ ν) := by
          rw [hfib]; exact Finset.sum_le_sum hinner
      _ = famWeight H Tq A0 * ∏ ν ∈ rem, threshold η (ℓ ν) := by rw [← Finset.sum_mul]; rfl
      _ < threshold η q * ∏ ν ∈ rem, threshold η (ℓ ν) :=
          mul_lt_mul_of_pos_right hA0_lt hprod_pos
      _ ≤ threshold η Tℓ.edges := hthr_le
  linarith

private lemma heavySpiderProj_admissible (H : Host) {s L η : ℕ} (hs : 2 ≤ s) (hη : 2 ≤ η)
    {S₀ : Finset ((spiderTree s (fun _ => L) false).V → H.V)} (hS₀ : S₀ ⊆ spiderInitFam H s L η)
    {ℓ : Fin s → ℕ} (hℓm : ℓ ∈ lensList s L) :
    IsAdmissible H (spiderTree s ℓ false) η
      (heavySpiderProj H s η ℓ (fun i => (mem_lensList.1 hℓm i).2)
        (spiderSurv H η S₀ ((lensList s L).idxOf ℓ))) := by
  classical
  have hℓ1 : ∀ i, 1 ≤ ℓ i := fun i => (mem_lensList.1 hℓm i).1
  have hℓL : ∀ i, ℓ i ≤ L := fun i => (mem_lensList.1 hℓm i).2
  let k := (lensList s L).idxOf ℓ
  let S := spiderSurv H η S₀ k
  have hSS₀ : S ⊆ spiderInitFam H s L η := (spiderSurv_mono H η S₀ (Nat.zero_le k)).trans hS₀
  let Tℓ := spiderTree s ℓ false
  let F := heavySpiderProj H s η ℓ hℓL S
  have hcopyF : ∀ ψ ∈ F, IsCopy H Tℓ ψ := by
    intro ψ hψ
    obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hψ).1
    rcases Finset.mem_filter.1 (hSS₀ hφS) with ⟨hφh, hφinj, _⟩
    have hcopy : IsCopy H (spiderTree s (fun _ => L) false) φ :=
      ⟨(Finset.mem_filter.1 hφh).2, hφinj⟩
    exact (spiderPrefixIso hℓL false).isCopy_comp.2 (IsCopy.restrict _ hcopy)
  refine ⟨hcopyF, fun u hu w hw ψ _ => ?_⟩
  rcases u with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩
  · -- Split at centre: branch is leg `i`.
    rcases w with ⟨⟩ | ⟨i, ⟨m, hm⟩⟩
    · exact hw.elim
    · have hm0 : m = 0 := hw; subst hm0
      have hbr := spiderTree_branch_center (len := ℓ) false i (hℓ1 i)
      let e1 := isoImage (T₁ := pathTree (ℓ i) false) (T₂ := Tℓ)
        (legPathPt ℓ i) (legPathPt_injective ℓ i) (legPathPt_adj_iff ℓ i) (legPathPt_side ℓ false i)
      let e2 := BipTree.subIsoOfEq (isSubtree_image (T₁ := pathTree (ℓ i) false) (T₂ := Tℓ)
        (legPathPt ℓ i) (legPathPt_injective ℓ i) (legPathPt_adj_iff ℓ i))
        (Tℓ.isSubtree_branch hw) hbr.symm
      let e := e1.trans e2
      rw [← e.isLight_image_comp H η]
      refine isLight_mono ?_ (retainedPaths_light H (hℓ1 i) hη false _)
      intro g hg
      obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨χ, hχF, rfl⟩ := Finset.mem_image.1 hχ'
      obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hχF).1
      have hret := spiderInitFam_leg hs (hSS₀ hφS) i (hℓ1 i) (hℓL i)
      convert hret using 1
      funext t
      change φ (spiderPrefixInc hℓL (legPathPt ℓ i t)) =
        φ (spiderPt (fun _ => L) i t.val (by have := t.isLt; have := hℓL i; omega))
      simp only [legPathPt, spiderPt]; split_ifs <;> rfl
  · -- Split inside leg `i`: `u = .inr ⟨i, r⟩` is nonleaf so `r + 1 < ℓ i`.
    have hrl : r + 1 < ℓ i := by
      by_contra hge
      have hreq : r = ℓ i - 1 := by omega
      have hlf : Tℓ.IsLeaf (.inr ⟨i, ⟨r, hr⟩⟩) :=
        (spiderTree_isLeaf_iff hs hℓ1 false _).2 ⟨i, by subst hreq; rfl⟩
      dsimp [Tℓ, BipTree.IsLeaf, BipTree.IsNonleaf] at hlf hu; omega
    have hw_cases : w = .inr ⟨i, ⟨r + 1, hrl⟩⟩ ∨ w = spiderPt ℓ i r (by omega) := by
      rcases w with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩
      · have hr0 : r = 0 := hw; right; subst hr0; rfl
      · rcases hw with ⟨hij, hstep⟩; dsimp at hij hstep; subst hij
        rcases hstep with h | h
        · left; congr 2; exact Fin.ext h.symm
        · right; cases r with
          | zero => omega
          | succ r => simp only [spiderPt_succ]; congr 2; exact Fin.ext (by dsimp; omega)
    rcases hw_cases with rfl | rfl
    · -- Outward branch: tail of leg `i`.
      have hbr := spiderTree_branch_tail (len := ℓ) false i r hrl
      let e1 := isoImage (T₁ := pathTree (ℓ i - (r + 1)) (pathSide false (r + 1))) (T₂ := Tℓ)
        (legTailPt ℓ i r hrl) (legTailPt_injective ℓ i r hrl) (legTailPt_adj_iff ℓ i r hrl)
        (legTailPt_side ℓ false i r hrl)
      let e2 := BipTree.subIsoOfEq (isSubtree_image
        (T₁ := pathTree (ℓ i - (r + 1)) (pathSide false (r + 1))) (T₂ := Tℓ)
        (legTailPt ℓ i r hrl) (legTailPt_injective ℓ i r hrl) (legTailPt_adj_iff ℓ i r hrl))
        (Tℓ.isSubtree_branch hw) hbr.symm
      let e := e1.trans e2
      rw [← e.isLight_image_comp H η]
      refine isLight_mono ?_ (retainedPaths_light H (by omega) hη _ _)
      intro g hg
      obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨χ, hχF, rfl⟩ := Finset.mem_image.1 hχ'
      obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hχF).1
      have hleg := spiderInitFam_leg hs (hSS₀ hφS) i (hℓ1 i) (hℓL i)
      have hsub := retainedPaths_subpath (j := ℓ i) (j' := ℓ i - (r + 1)) (a := r + 1)
        (by omega) (by omega) hleg
      convert hsub using 1
      funext t
      change φ (spiderPrefixInc hℓL (legTailPt ℓ i r hrl t)) =
        φ (spiderPt (fun _ => L) i (r + 1 + t.val) (by have := t.isLt; have := hℓL i; omega))
      simp only [legTailPt, spiderPrefixInc, spiderPt, show r + 1 + t.val ≠ 0 by omega,
        ↓reduceDIte, show r + 1 + t.val - 1 = r + t.val by omega]
    · -- Inward branch: strictly shorter spider `ℓ' = update ℓ i (r + 1)`.
      let ℓ' := Function.update ℓ i (r + 1)
      have hle : ∀ j, ℓ' j ≤ ℓ j := fun j =>
        if hj : j = i then by simp [ℓ', hj]; omega else by simp [ℓ', hj]
      have hℓ'm : ℓ' ∈ lensList s L := mem_lensList.2 fun j => by
        by_cases hj : j = i
        · subst hj; have := hℓL j; simp [ℓ']; omega
        · simp only [ℓ', Function.update_of_ne hj]; exact ⟨hℓ1 j, hℓL j⟩
      have hℓ'L : ∀ j, ℓ' j ≤ L := fun j => (hle j).trans (hℓL j)
      have hsum_lt : ∑ j : Fin s, ℓ' j < ∑ j : Fin s, ℓ j := by
        refine Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, by simp [ℓ', hrl]⟩
      have hidx : (lensList s L).idxOf ℓ' + 1 ≤ k := idxOf_lt_of_sum_lt hℓ'm hℓm hsum_lt
      have hbr := spiderTree_branch_inward (len := ℓ) false i r hr
      let e1 := spiderPrefixIso hle false
      let e2 := BipTree.subIsoOfEq (isSubtree_image (T₁ := spiderTree s ℓ' false) (T₂ := Tℓ)
        (spiderPrefixInc hle) (spiderPrefixInc_injective hle) (spiderPrefixInc_adj_iff hle))
        (Tℓ.isSubtree_branch hw) hbr.symm
      let e := e1.trans e2
      rw [← e.isLight_image_comp H η]
      refine isLight_mono ?_ (spiderSurv_light_after H (by omega) S₀ hℓ'm hℓ'L hidx _)
      intro g hg
      obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨χ, hχF, rfl⟩ := Finset.mem_image.1 hχ'
      obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hχF).1
      refine Finset.mem_image.2 ⟨φ, hφS, ?_⟩
      funext x; rcases x with ⟨⟩ | ⟨j, ⟨m, hm⟩⟩ <;> rfl

/-- Dimensionless loss factor summed over all valid leg-length vectors `ℓ ∈ {1, ..., L}^s`. -/
noncomputable def spiderLossFactor (s L : ℕ) : ℝ :=
  ∑ ℓ ∈ validLens s L, 2 * ((spiderTree s ℓ false).numExtPairs : ℝ)

private lemma spiderLossFactor_nonneg (s L : ℕ) : 0 ≤ spiderLossFactor s L :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **Section 6.1 (Spider deletion process)**: starting from `S₀ = spiderInitFam H s L η`,
returns robust subfamilies `F' ℓ` (empty whenever some pair sums to `≤ L`) and the surviving
family `Sfin ⊆ S₀` with all leaf classes light, such that the total weight of elements of
`S₀ \ Sfin` avoiding every `F' ℓ` is at most `spiderLossFactor s L * η / H.b * treeNorm H T`. -/
theorem spider_deletion_process (H : Host) {s L η : ℕ} (hs : 2 ≤ s) (hL : 1 ≤ L)
    (hη : 2 * (s * L) ^ 2 ≤ η) :
    ∃ (F' : (ℓ : Fin s → ℕ) → Finset ((spiderTree s ℓ false).V → H.V))
      (Sfin Sbad : Finset ((spiderTree s (fun _ => L) false).V → H.V)),
      (∀ ℓ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → IsRobust H (spiderTree s ℓ false) η (F' ℓ)) ∧
      (∀ ℓ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → (∃ i j, i ≠ j ∧ ℓ i + ℓ j ≤ L) → F' ℓ = ∅) ∧
      Sfin ⊆ spiderInitFam H s L η ∧
      (∀ y, IsLight H (spiderTree s (fun _ => L) false) η Sfin y) ∧
      (∀ φ ∈ spiderInitFam H s L η \ Sfin,
        (∀ ℓ (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L),
          spiderPrefixMap (ℓ' := ℓ) (fun i => (hℓ i).2) φ ∉ F' ℓ) → φ ∈ Sbad) ∧
      famWeight H (spiderTree s (fun _ => L) false) Sbad /
        treeNorm H (spiderTree s (fun _ => L) false) ≤
        spiderLossFactor s L * (η : ℝ) / H.b := by
  classical
  let S₀ := spiderInitFam H s L η
  let T := spiderTree s (fun _ => L) false
  have hsL : 1 ≤ s * L := by have := Nat.mul_le_mul (show 1 ≤ s by omega) hL; simpa using this
  have hη2 : 2 ≤ η := le_trans
    (Nat.mul_le_mul_left 2 (by simpa [← sq] using Nat.mul_le_mul hsL hsL)) hη
  have hstep_rob : ∀ (ℓ : Fin s → ℕ) (hℓm : ℓ ∈ lensList s L),
      ∃ G ⊆ heavySpiderProj H s η ℓ (fun i => (mem_lensList.1 hℓm i).2)
          (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)),
        IsRobust H (spiderTree s ℓ false) η G ∧
        famWeight H (spiderTree s ℓ false)
            (heavySpiderProj H s η ℓ (fun i => (mem_lensList.1 hℓm i).2)
              (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)) \ G) ≤
          2 * ((spiderTree s ℓ false).numExtPairs : ℝ) * (η : ℝ) *
            treeNorm H (spiderTree s ℓ false) / H.b := by
    intro ℓ hℓm
    have hℓ1 := fun i => (mem_lensList.1 hℓm i).1
    have hℓL := fun i => (mem_lensList.1 hℓm i).2
    have hed2 : 2 ≤ (spiderTree s ℓ false).edges := by
      rw [spiderTree_edges]
      calc 2 ≤ s := hs
        _ = ∑ _i : Fin s, 1 := by simp
        _ ≤ ∑ i : Fin s, ℓ i := Finset.sum_le_sum fun i _ => hℓ1 i
    have hedU : (spiderTree s ℓ false).edges ≤ s * L := by
      rw [spiderTree_edges]
      calc ∑ i : Fin s, ℓ i ≤ ∑ _i : Fin s, L := Finset.sum_le_sum fun i _ => hℓL i
        _ = s * L := by simp
    have hη' : 2 * (spiderTree s ℓ false).edges ^ 2 ≤ η := le_trans (by
      have := Nat.mul_le_mul hedU hedU; rw [← sq, ← sq] at this; omega) hη
    have hadm := heavySpiderProj_admissible H hs hη2 Finset.Subset.rfl hℓm
    have hhv : ∀ ψ ∈ heavySpiderProj H s η ℓ hℓL (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)),
        IsHeavy H (spiderTree s ℓ false) η
          (heavySpiderProj H s η ℓ hℓL (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)))
          ((spiderTree s ℓ false).leafVec ψ) := by
      intro ψ hψ
      rcases Finset.mem_filter.1 hψ with ⟨_, hh⟩
      have hlc : (spiderTree s ℓ false).leafClass
          (heavySpiderProj H s η ℓ hℓL (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)))
          ((spiderTree s ℓ false).leafVec ψ) =
          (spiderTree s ℓ false).leafClass
            ((spiderSurv H η S₀ ((lensList s L).idxOf ℓ)).image (spiderPrefixMap hℓL))
            ((spiderTree s ℓ false).leafVec ψ) := by
        ext χ; simp only [BipTree.leafClass, heavySpiderProj, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hh⟩, h.2⟩⟩
      simpa [IsHeavy, hlc] using hh
    exact lem_robust H (spiderTree s ℓ false) hed2 hη' hadm hhv
  let F' : (ℓ : Fin s → ℕ) → Finset ((spiderTree s ℓ false).V → H.V) := fun ℓ =>
    if h : ℓ ∈ lensList s L then (hstep_rob ℓ h).choose else ∅
  let Sfin := spiderSurv H η S₀ (lensList s L).length
  let Sbad := (S₀ \ Sfin).filter fun φ =>
    ∀ ℓ (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L),
      spiderPrefixMap (ℓ' := ℓ) (fun i => (hℓ i).2) φ ∉ F' ℓ
  refine ⟨F', Sfin, Sbad, ?_, ?_, spiderSurv_mono H η S₀ (Nat.zero_le _), ?_,
    fun φ hφ hav => Finset.mem_filter.2 ⟨hφ, hav⟩, ?_⟩
  · intro ℓ hℓ
    have hℓm : ℓ ∈ lensList s L := mem_lensList.2 hℓ
    simpa [F', hℓm] using (hstep_rob ℓ hℓm).choose_spec.2.1
  · intro ℓ hℓ ⟨i, j, hne, hshort⟩
    have hℓm : ℓ ∈ lensList s L := mem_lensList.2 hℓ
    have hsub := (hstep_rob ℓ hℓm).choose_spec.1
    have hemp := heavySpiderProj_eq_empty_of_short H hs hη2
      (fun r => (hℓ r).1) (fun r => (hℓ r).2) hne hshort
      (spiderSurv_mono H η S₀ (Nat.zero_le ((lensList s L).idxOf ℓ)))
    have hemp' : (hstep_rob ℓ hℓm).choose = ∅ := Finset.subset_empty.1 (hsub.trans hemp.subset)
    simp [F', hℓm, hemp']
  · intro y
    have hfull : (fun _ : Fin s => L) ∈ lensList s L := mem_lensList.2 fun _ => ⟨hL, le_rfl⟩
    have hl := spiderSurv_light_after H (η := η) (by omega) S₀ hfull (fun _ => le_rfl)
      (List.idxOf_lt_length_iff.2 hfull) y
    have himg : Sfin.image (spiderPrefixMap (ℓ' := fun _ => L) (ℓ := fun _ => L) (fun _ => le_rfl)) =
        Sfin := by
      have : spiderPrefixMap (ℓ' := fun _ : Fin s => L) (ℓ := fun _ => L) (fun _ => le_rfl) (α := H.V) = id := by
        funext φ x; rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩ <;> rfl
      simp [this]
    simpa [Sfin, himg] using hl
  · let loss : (Fin s → ℕ) → Finset (T.V → H.V) := fun ℓ =>
      if h : ℓ ∈ lensList s L then
        let hℓL : ∀ i, ℓ i ≤ L := fun i => (mem_lensList.1 h i).2
        S₀.filter fun φ => spiderPrefixMap hℓL φ ∈
          heavySpiderProj H s η ℓ hℓL (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)) \ F' ℓ
      else ∅
    have hcov : ((S₀ \ Sfin).filter fun φ =>
        ∀ ℓ (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L),
          spiderPrefixMap (ℓ' := ℓ) (fun i => (hℓ i).2) φ ∉ F' ℓ) ⊆
        (validLens s L).biUnion loss := by
      intro φ hφ
      rcases Finset.mem_filter.1 hφ with ⟨hdiff, havoid⟩
      rcases Finset.mem_sdiff.1 hdiff with ⟨hφ0, hφn⟩
      have hex : ∃ n < (lensList s L).length,
          φ ∈ spiderSurv H η S₀ n ∧ φ ∉ spiderSurv H η S₀ (n + 1) := by
        by_contra hall; push Not at hall
        have : ∀ n ≤ (lensList s L).length, φ ∈ spiderSurv H η S₀ n := by
          intro n; induction n with
          | zero => intro _; exact hφ0
          | succ n ih => intro hn; exact hall n (by omega) (ih (by omega))
        exact hφn (this _ le_rfl)
      obtain ⟨n, hnl, hφin, hφout⟩ := hex
      set ℓ := (lensList s L)[n]
      have hℓm : ℓ ∈ lensList s L := List.getElem_mem hnl
      have hℓv : ℓ ∈ validLens s L := mem_validLens.2 (mem_lensList.1 hℓm)
      have hidx : (lensList s L).idxOf ℓ = n := List.Nodup.idxOf_getElem (nodup_lensList s L) n hnl
      refine Finset.mem_biUnion.2 ⟨ℓ, hℓv, ?_⟩
      simp only [loss, hℓm, ↓reduceDIte, Finset.mem_filter, hφ0, true_and, Finset.mem_sdiff]
      refine ⟨?_, havoid ℓ (mem_lensList.1 hℓm)⟩
      dsimp only [spiderSurv] at hφout
      simp only [hnl, ↓reduceDIte] at hφout
      simp only [Finset.mem_filter, hφin, true_and, not_not] at hφout
      simpa only [hidx] using hφout
    have hterm : ∀ ℓ ∈ validLens s L,
        famWeight H T (loss ℓ) / treeNorm H T ≤
          2 * ((spiderTree s ℓ false).numExtPairs : ℝ) * (η : ℝ) / H.b := by
      intro ℓ hℓv
      have hℓm : ℓ ∈ lensList s L := mem_lensList.2 (mem_validLens.1 hℓv)
      have hℓL : ∀ i, ℓ i ≤ L := fun i => (mem_validLens.1 hℓv i).2
      simp only [loss, hℓm, ↓reduceDIte, F']
      have hproj := famWeight_iso_sub_le (H := H) (T := T) (F := S₀)
        (isSubtree_image (T₁ := spiderTree s ℓ false) (T₂ := T)
          (spiderPrefixInc hℓL) (spiderPrefixInc_injective hℓL) (spiderPrefixInc_adj_iff hℓL))
        (spiderPrefixIso hℓL false)
        (fun φ hφ => (Finset.mem_filter.1 (Finset.mem_filter.1 hφ).1).2)
        (heavySpiderProj H s η ℓ hℓL (spiderSurv H η S₀ ((lensList s L).idxOf ℓ)) \
          (hstep_rob ℓ hℓm).choose)
      refine hproj.trans ?_
      rw [div_le_iff₀ (treeNorm_pos _ _)]
      have hbd := (hstep_rob ℓ hℓm).choose_spec.2.2
      linarith [show 2 * ((spiderTree s ℓ false).numExtPairs : ℝ) * (η : ℝ) *
          treeNorm H (spiderTree s ℓ false) / H.b =
          2 * ((spiderTree s ℓ false).numExtPairs : ℝ) * (η : ℝ) / H.b *
          treeNorm H (spiderTree s ℓ false) by ring]
    calc famWeight H T _ / treeNorm H T
        ≤ famWeight H T ((validLens s L).biUnion loss) / treeNorm H T :=
            div_le_div_of_nonneg_right (famWeight_mono hcov) (treeNorm_pos H T).le
      _ ≤ (∑ ℓ ∈ validLens s L, famWeight H T (loss ℓ)) / treeNorm H T :=
            div_le_div_of_nonneg_right (famWeight_biUnion_le' H T _ _) (treeNorm_pos H T).le
      _ = ∑ ℓ ∈ validLens s L, famWeight H T (loss ℓ) / treeNorm H T := Finset.sum_div _ _ _
      _ ≤ ∑ ℓ ∈ validLens s L, 2 * ((spiderTree s ℓ false).numExtPairs : ℝ) * (η : ℝ) / H.b :=
            Finset.sum_le_sum hterm
      _ = spiderLossFactor s L * (η : ℝ) / H.b := by
            dsimp [spiderLossFactor]; rw [Finset.sum_mul, Finset.sum_div]

/-! ## Section 5: Lemma 7 (`lem_targets`) -/

private lemma lem_targets_single (H : Host) {s k η : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k)
    {ℓ d : Fin s → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ 2 * k)
    (hℓ_sum : ∀ i j, i ≠ j → 2 * k < ℓ i + ℓ j)
    (hd_even : ∀ i, Even (d i)) (hd_lo : ∀ i, 2 * ℓ i ≤ 2 * k + d i) (hd_hi : ∀ i, d i ≤ ℓ i)
    {F' : Finset ((spiderTree s ℓ false).V → H.V)}
    (hR : IsRobust H (spiderTree s ℓ false) η F')
    {φ : (spiderTree s ℓ false).V → H.V} (hφ : φ ∈ F')
    {W : Finset H.V} (hW : W.card + s * (2 * k) + 1 ≤ η) :
    ∃ ψ : (spiderTree s (fun _ => 2 * k) false).V → H.V,
      IsCopy H (spiderTree s (fun _ => 2 * k) false) ψ ∧
      (∀ i : Fin s, ψ (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) =
        φ (spiderPt ℓ i (d i) (hd_hi i))) ∧
      ∀ u, ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u → ψ u ∉ W := by
  classical
  let Tℓ := spiderTree s ℓ false
  let Tk := spiderTree s (fun _ => 2 * k) false
  have hℓ1 : ∀ i, 1 ≤ ℓ i := fun i => (hℓ i).1
  have hℓ2 : ∀ i, ℓ i ≤ 2 * k := fun i => (hℓ i).2
  have hTℓ2 : 2 ≤ Tℓ.edges := by
    rw [spiderTree_edges]
    calc 2 ≤ s := hs
      _ = ∑ _i : Fin s, 1 := by simp
      _ ≤ ∑ i : Fin s, ℓ i := Finset.sum_le_sum fun i _ => hℓ1 i
  have hlf : ∀ i : Fin s, Tℓ.IsLeaf (spiderLeaf ℓ hℓ1 i) :=
    fun i => (spiderTree_isLeaf_iff hs hℓ1 false _).2 ⟨i, rfl⟩
  let lfV : Fin s → Tℓ.Leaf := fun i => ⟨spiderLeaf ℓ hℓ1 i, hlf i⟩
  let mark : Fin s → H.V := fun i => φ (spiderPt ℓ i (d i) (hd_hi i))
  -- Step 1: Extend the inner subtree up to the marks while avoiding `W`.
  let S := spiderPrefixSet ℓ d
  have hS : Tℓ.IsSubtree S := isSubtree_spiderPrefixSet hd_hi false
  obtain ⟨ψ₁, hψ₁F, hψ₁S, hψ₁W⟩ := hR.exists_extend_subtree_avoid hS Tℓ.isSubtree_univ
    (Finset.subset_univ S) hφ (W := W) (fun _ => by omega)
  have hψ₁copy : IsCopy H Tℓ ψ₁ := hR.1 ψ₁ hψ₁F
  have hψ₁mark : ∀ i : Fin s, ψ₁ (spiderPt ℓ i (d i) (hd_hi i)) = mark i := by
    intro i; apply hψ₁S
    have hmem : ∀ (r : ℕ) (hr : r ≤ ℓ i), r ≤ d i → spiderPt ℓ i r hr ∈ S := by
      intro r; cases r with
      | zero => intro _ _; simp [S, spiderPrefixSet, spiderPt]
      | succ m => intro hr hrd; simp only [S, spiderPrefixSet, spiderPt_succ, Finset.mem_filter,
          Finset.mem_univ, true_and]; omega
    exact hmem (d i) (hd_hi i) le_rfl
  let Q : (i : Fin s) → Fin (ℓ i - d i + 1) → H.V :=
    fun i t => ψ₁ (spiderPt ℓ i (d i + t.val) (by have := hd_hi i; omega))
  have hQ_path : ∀ i : Fin s,
      IsSimplePath H.graph (ℓ i - d i) (mark i) (ψ₁ (spiderLeaf ℓ hℓ1 i)) (Q i) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have := hψ₁copy.2 hxy
      rw [spiderPt_eq_iff] at this; exact Fin.ext (by omega)
    · simpa [Q] using hψ₁mark i
    · have : d i + (ℓ i - d i) = ℓ i := Nat.add_sub_of_le (hd_hi i)
      simp only [Q, Fin.val_last, this, spiderPt_len ℓ hℓ1 i]
    · intro t
      refine hψ₁copy.1.2 _ _ ((spiderPt_adj_same _ _).2 (Or.inl ?_))
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hQ_notW : ∀ (i : Fin s) (t : Fin (ℓ i - d i + 1)), 0 < t.val → Q i t ∉ W := by
    intro i t ht
    refine hψ₁W _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩)
    simp only [S, spiderPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, spiderPt,
      show d i + t.val ≠ 0 by omega, ↓reduceDIte]
    omega
  have hQ_disj : ∀ (i₁ i₂ : Fin s), i₁ ≠ i₂ →
      ∀ (t₁ : Fin (ℓ i₁ - d i₁ + 1)) (t₂ : Fin (ℓ i₂ - d i₂ + 1)), Q i₁ t₁ ≠ Q i₂ t₂ := by
    intro i₁ i₂ hne t₁ t₂ heq
    have := hψ₁copy.2 heq
    rw [spiderPt_eq_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨hi, _⟩
    · have hs' := hℓ_sum i₁ i₂ hne
      have hd1 := hd_lo i₁; have hd2 := hd_lo i₂
      omega
    · exact hne hi
  let U₀ : Finset H.V := Finset.univ.biUnion fun i : Fin s =>
    (Finset.univ : Finset (Fin (ℓ i - d i + 1))).image (Q i)
  have hQ_mem_U₀ : ∀ (i : Fin s) (t : Fin (ℓ i - d i + 1)), Q i t ∈ U₀ :=
    fun i t => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hU₀_card : U₀.card ≤ ∑ i : Fin s, (ℓ i - d i + 1) :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (by simp))
  -- Step 2: Move each leaf `i` in turn by `2 * step i = 2k + d i - 2 ℓ i` edges.
  let step : Fin s → ℕ := fun i => (2 * k + d i - 2 * ℓ i) / 2
  have hstep2 : ∀ i : Fin s, 2 * step i = 2 * k + d i - 2 * ℓ i := by
    intro i; obtain ⟨m, hm⟩ := hd_even i; dsimp [step]; omega
  have hmove : ∀ (m : ℕ), m ≤ s →
      ∃ (χ : Tℓ.V → H.V) (P : (i : Fin s) → Fin (2 * step i + 1) → H.V),
        χ ∈ F' ∧
        (∀ i : Fin s, m ≤ i.val → χ (spiderLeaf ℓ hℓ1 i) = ψ₁ (spiderLeaf ℓ hℓ1 i)) ∧
        (∀ i : Fin s, i.val < m →
          IsSimplePath H.graph (2 * step i) (ψ₁ (spiderLeaf ℓ hℓ1 i))
            (χ (spiderLeaf ℓ hℓ1 i)) (P i)) ∧
        (∀ i : Fin s, i.val < m → ∀ t : Fin (2 * step i + 1), 0 < t.val →
          P i t ∉ W ∧ P i t ∉ U₀) ∧
        (∀ i₁ i₂ : Fin s, i₁.val < m → i₂.val < m → i₁ ≠ i₂ →
          ∀ t₁ t₂, 0 < t₁.val → 0 < t₂.val → P i₁ t₁ ≠ P i₂ t₂) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨ψ₁, fun i _ => ψ₁ (spiderLeaf ℓ hℓ1 i), hψ₁F, fun _ _ => rfl,
        fun _ h => by omega, fun _ h => by omega, fun _ _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨χ, P, hχF, hfix, hPp, hPav, hPdisj⟩ := ih (by omega)
      let i₀ : Fin s := ⟨m, hm⟩
      let prevIdx : Finset (Fin s) := Finset.univ.filter fun i => i.val < m
      let Uprev : Finset H.V := prevIdx.biUnion fun i =>
        (Finset.univ.filter fun t : Fin (2 * step i + 1) => 0 < t.val).image (P i)
      have hUprev_card : Uprev.card ≤ ∑ i ∈ prevIdx, 2 * step i := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
        refine Finset.card_image_le.trans ?_
        have hsub : (Finset.univ.filter fun t : Fin (2 * step i + 1) => 0 < t.val) ⊆
            (Finset.univ : Finset (Fin (2 * step i + 1))).erase 0 := by
          intro t ht; refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
          have := (Finset.mem_filter.1 ht).2; subst h; simp at this
        exact (Finset.card_le_card hsub).trans (by simp)
      have hUprev_add : U₀.card + Uprev.card + 2 * step i₀ ≤ s * (2 * k) := by
        have hi0_not : i₀ ∉ prevIdx := by simp [prevIdx, i₀]
        have hsum_step : Uprev.card + 2 * step i₀ ≤ ∑ i ∈ insert i₀ prevIdx, 2 * step i := by
          rw [Finset.sum_insert hi0_not]; omega
        have hle_univ : ∑ i ∈ insert i₀ prevIdx, 2 * step i ≤ ∑ i : Fin s, 2 * step i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have htot : ∑ i : Fin s, (ℓ i - d i + 1) + ∑ i : Fin s, 2 * step i ≤ s * (2 * k) := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin s, ((ℓ i - d i + 1) + 2 * step i)
              ≤ ∑ _i : Fin s, 2 * k := Finset.sum_le_sum fun i _ => by
                have := hstep2 i; have := hℓ1 i; have := hℓ2 i; have := hd_hi i; have := hd_lo i
                omega
            _ = s * (2 * k) := by simp
        omega
      let Wcur := W ∪ (U₀ ∪ Uprev)
      have hWcur : Wcur.card + 2 * step i₀ + 1 ≤ η := by
        have h1 := Finset.card_union_le W (U₀ ∪ Uprev)
        have h2 := Finset.card_union_le U₀ Uprev
        dsimp only [Wcur]; omega
      obtain ⟨χ', P₀, hχ'F, _, hχ'oth, hP₀p, hP₀av⟩ :=
        hR.move_leaf hTℓ2 (hlf i₀) (step i₀) hχF Wcur hWcur
      have hχi0 : χ (spiderLeaf ℓ hℓ1 i₀) = ψ₁ (spiderLeaf ℓ hℓ1 i₀) := hfix i₀ le_rfl
      rw [hχi0] at hP₀p
      let P' : (i : Fin s) → Fin (2 * step i + 1) → H.V := fun i =>
        if h : i = i₀ then h ▸ P₀ else P i
      refine ⟨χ', P', hχ'F, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hne : spiderLeaf ℓ hℓ1 i ≠ spiderLeaf ℓ hℓ1 i₀ := by
          intro h; have := congrArg Sigma.fst (Sum.inr.inj h); dsimp [i₀] at this
          have := congrArg Fin.val this; dsimp only at this; omega
        rw [hχ'oth _ (hlf i) hne, hfix i (by omega)]
      · intro i hi
        by_cases heq : i = i₀
        · subst heq; simpa [P'] using hP₀p
        · have hne : spiderLeaf ℓ hℓ1 i ≠ spiderLeaf ℓ hℓ1 i₀ := by
            intro h; exact heq (congrArg Sigma.fst (Sum.inr.inj h))
          simpa [P', heq, hχ'oth _ (hlf i) hne] using hPp i (by
            have : i.val ≠ m := fun h => heq (Fin.ext h); omega)
      · intro i hi t ht
        by_cases heq : i = i₀
        · subst heq
          have hav := hP₀av t ht
          simp only [P', ↓reduceDIte]
          exact ⟨fun h => hav (Finset.mem_union_left _ h),
            fun h => hav (Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩
        · have him : i.val < m := by have : i.val ≠ m := fun h => heq (Fin.ext h); omega
          simpa [P', heq] using hPav i him t ht
      · intro i₁ i₂ h1 h2 hne t₁ t₂ ht1 ht2
        by_cases e1 : i₁ = i₀
        · subst e1
          have h2m : i₂.val < m := by have : i₂.val ≠ m := fun h => hne (Fin.ext h.symm); omega
          simp only [P', ↓reduceDIte, hne.symm]
          intro heq
          have hav := hP₀av t₁ ht1
          apply hav; refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          rw [heq]
          exact Finset.mem_biUnion.2 ⟨i₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2m⟩,
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht2⟩)⟩
        · by_cases e2 : i₂ = i₀
          · subst e2
            have h1m : i₁.val < m := by have : i₁.val ≠ m := fun h => hne (Fin.ext h); omega
            simp only [P', ↓reduceDIte, hne]
            intro heq
            have hav := hP₀av t₂ ht2
            apply hav; refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            rw [← heq]
            exact Finset.mem_biUnion.2 ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1m⟩,
              Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1⟩)⟩
          · have h1m : i₁.val < m := by have : i₁.val ≠ m := fun h => e1 (Fin.ext h); omega
            have h2m : i₂.val < m := by have : i₂.val ≠ m := fun h => e2 (Fin.ext h); omega
            simp only [P', e1, e2, ↓reduceDIte]
            exact hPdisj i₁ i₂ h1m h2m hne t₁ t₂ ht1 ht2
  obtain ⟨χ, P, hχF, _, hPp, hPav, hPdisj⟩ := hmove s le_rfl
  -- Step 3: Pick `θ ∈ F'` sharing `χ`'s leaves whose interior avoids `W ∪ U_all`.
  let Ugrow : Finset H.V := Finset.univ.biUnion fun i : Fin s =>
    (Finset.univ.filter fun t : Fin (2 * step i + 1) => 0 < t.val).image (P i)
  let Uall := U₀ ∪ Ugrow
  have hUgrow_card : Ugrow.card ≤ ∑ i : Fin s, 2 * step i := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_image_le.trans ?_)
    have hsub : (Finset.univ.filter fun t : Fin (2 * step i + 1) => 0 < t.val) ⊆
        (Finset.univ : Finset (Fin (2 * step i + 1))).erase 0 := by
      intro t ht; refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
      have := (Finset.mem_filter.1 ht).2; subst h; simp at this
    exact (Finset.card_le_card hsub).trans (by simp)
  have hP_mem_Uall : ∀ (i : Fin s) (t : Fin (2 * step i + 1)), P i t ∈ Uall := by
    intro i t
    rcases eq_or_lt_of_le (Nat.zero_le t.val) with h0 | hpos
    · have ht0 : t = 0 := Fin.ext h0.symm
      rw [ht0, (hPp i i.isLt).2.1, ← (hQ_path i).2.2.1]
      exact Finset.mem_union_left _ (hQ_mem_U₀ i _)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)⟩)
  have hWU_card : (W ∪ Uall).card < η := by
    have h1 := Finset.card_union_le W Uall
    have h2 := Finset.card_union_le U₀ Ugrow
    have h3 : ∑ i : Fin s, (ℓ i - d i + 1) + ∑ i : Fin s, 2 * step i ≤ s * (2 * k) := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _i : Fin s, 2 * k := Finset.sum_le_sum fun i _ => by
              have := hstep2 i; have := hℓ1 i; have := hℓ2 i; have := hd_hi i; have := hd_lo i
              omega
        _ = s * (2 * k) := by simp
    dsimp only [Uall] at h1 ⊢; omega
  obtain ⟨θ, hθF, hθlf, hθav⟩ := hR.exists_avoid_interior hχF hWU_card
  have hθcopy : IsCopy H Tℓ θ := hR.1 θ hθF
  have hθ_nonleaf : ∀ (i : Fin s) (t : Fin (ℓ i + 1)), t.val < ℓ i →
      ¬ Tℓ.IsLeaf (legPathPt ℓ i t) := by
    intro i t ht hl
    obtain ⟨j, hj⟩ := (spiderTree_isLeaf_iff hs hℓ1 false _).1 hl
    have := (spiderPt_eq_iff (len := ℓ) (i₁ := i) (i₂ := j) (r₁ := t.val) (r₂ := ℓ j)
      (by omega) le_rfl).1 (by rwa [spiderPt_len ℓ hℓ1 j])
    have hj1 := hℓ1 j
    rcases this with ⟨_, h⟩ | ⟨rfl, h⟩ <;> omega
  -- Step 4: Glue `A_i`, `P_i ∘ rev`, `Q_i ∘ rev` along each leg `i`.
  have hlen_eq : ∀ i : Fin s, ℓ i + 2 * step i + (ℓ i - d i) = 2 * k := by
    intro i; have := hstep2 i; have := hd_hi i; have := hd_lo i; omega
  let A : (i : Fin s) → Fin (ℓ i + 1) → H.V := fun i t => θ (legPathPt ℓ i t)
  let B : (i : Fin s) → Fin (2 * step i + 1) → H.V := fun i => P i ∘ Fin.rev
  let C : (i : Fin s) → Fin (ℓ i - d i + 1) → H.V := fun i => Q i ∘ Fin.rev
  let AB : (i : Fin s) → Fin (ℓ i + 2 * step i + 1) → H.V := fun i => concatPath (A i) (B i)
  let Rleg : (i : Fin s) → Fin (2 * k + 1) → H.V := fun i t =>
    concatPath (AB i) (C i) ⟨t.val, by have := hlen_eq i; have := t.isLt; omega⟩
  have hA_path : ∀ i : Fin s, IsSimplePath H.graph (ℓ i) (θ (.inl ())) (χ (spiderLeaf ℓ hℓ1 i)) (A i) := by
    intro i
    refine ⟨fun x y hxy => legPathPt_injective ℓ i (hθcopy.2 hxy), rfl, ?_, fun t =>
      hθcopy.1.2 _ _ ((legPathPt_adj_iff ℓ i _ _).2 (Or.inl rfl))⟩
    have hpt : legPathPt ℓ i (Fin.last (ℓ i)) = spiderLeaf ℓ hℓ1 i := spiderPt_len ℓ hℓ1 i
    simp only [A, hpt]; exact congrFun hθlf (lfV i)
  have hAB_path : ∀ i : Fin s,
      IsSimplePath H.graph (ℓ i + 2 * step i) (θ (.inl ())) (ψ₁ (spiderLeaf ℓ hℓ1 i)) (AB i) := by
    intro i
    refine (hA_path i).append (hPp i i.isLt).rev fun a b ha _ heq => ?_
    refine hθav _ (hθ_nonleaf i a ha) (Finset.mem_union_right _ ?_)
    change A i a ∈ Uall; rw [heq]; exact hP_mem_Uall i (Fin.rev b)
  have hR_path : ∀ i : Fin s, IsSimplePath H.graph (2 * k) (θ (.inl ())) (mark i) (Rleg i) := by
    intro i
    refine ((hAB_path i).append (hQ_path i).rev fun x c hx _ heq => ?_).cast (hlen_eq i)
    have hCmem : C i c ∈ U₀ := hQ_mem_U₀ i (Fin.rev c)
    dsimp only [AB, concatPath] at heq
    split_ifs at heq with hxl
    · rcases lt_or_eq_of_le hxl with hlt | hxeq
      · refine hθav _ (hθ_nonleaf i ⟨x.val, by omega⟩ hlt)
          (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        change A i ⟨x.val, by omega⟩ ∈ U₀; rw [heq]; exact hCmem
      · have he : A i ⟨x.val, by omega⟩ = P i (Fin.last (2 * step i)) := by
          have : (⟨x.val, by omega⟩ : Fin (ℓ i + 1)) = Fin.last (ℓ i) := Fin.ext hxeq
          rw [this, (hA_path i).2.2.1, (hPp i i.isLt).2.2.1]
        have hpos : 0 < 2 * step i := by omega
        exact (hPav i i.isLt (Fin.last (2 * step i)) (by simpa using hpos)).2
          (by rw [← he, heq]; exact hCmem)
    · have hpos : 0 < (Fin.rev (⟨x.val - ℓ i, by have := x.isLt; omega⟩ : Fin (2 * step i + 1))).val := by
        simp only [Fin.val_rev]; have := x.isLt; omega
      exact (hPav i i.isLt _ hpos).2 (by change B i _ ∈ U₀; rw [heq]; exact hCmem)
  have hR_zone2 : ∀ (i : Fin s) (t : Fin (2 * k + 1))
      (h1 : ℓ i ≤ t.val), t.val < ℓ i + 2 * step i →
      Rleg i t = P i ⟨ℓ i + 2 * step i - t.val, by omega⟩ := by
    intro i t h1 h2
    dsimp only [Rleg, AB, concatPath]
    simp only [show t.val ≤ ℓ i + 2 * step i by omega, ↓reduceDIte]
    split_ifs with h3
    · have hteq : (⟨t.val, by omega⟩ : Fin (ℓ i + 1)) = Fin.last (ℓ i) :=
        Fin.ext (by dsimp only [Fin.val_last]; omega)
      rw [hteq, (hA_path i).2.2.1, ← (hPp i i.isLt).2.2.1]
      exact congrArg (P i) (Fin.ext (by dsimp only [Fin.val_last]; omega))
    · dsimp only [B, Function.comp_apply, Fin.rev]
      exact congrArg (P i) (Fin.ext (by dsimp only; omega))
  have hR_zone3 : ∀ (i : Fin s) (t : Fin (2 * k + 1))
      (h1 : ℓ i + 2 * step i ≤ t.val),
      Rleg i t = Q i ⟨2 * k - t.val, by have := hlen_eq i; omega⟩ := by
    intro i t h1
    dsimp only [Rleg, concatPath]
    split_ifs with h2
    · have hteq : (⟨t.val, by have := hlen_eq i; have := t.isLt; omega⟩ : Fin (ℓ i + 2 * step i + 1)) =
          Fin.last (ℓ i + 2 * step i) := Fin.ext (by dsimp only [Fin.val_last]; omega)
      rw [hteq, (hAB_path i).2.2.1, ← (hQ_path i).2.2.1]
      exact congrArg (Q i) (Fin.ext (by have := hlen_eq i; dsimp only [Fin.val_last]; omega))
    · dsimp only [C, Function.comp_apply, Fin.rev]
      exact congrArg (Q i) (Fin.ext (by have := hlen_eq i; have := t.isLt; dsimp only; omega))
  have hR_notW : ∀ (i : Fin s) (t : Fin (2 * k + 1)), t.val < 2 * k → Rleg i t ∉ W := by
    intro i t ht
    by_cases h1 : t.val < ℓ i
    · have heq : Rleg i t = θ (legPathPt ℓ i ⟨t.val, by omega⟩) := by
        simp only [Rleg, AB, concatPath, A, show t.val ≤ ℓ i + 2 * step i by omega,
          show t.val ≤ ℓ i by omega, ↓reduceDIte]
      rw [heq]; exact fun hw => hθav _ (hθ_nonleaf i ⟨t.val, by omega⟩ h1) (Finset.mem_union_left _ hw)
    · by_cases h2 : t.val < ℓ i + 2 * step i
      · rw [hR_zone2 i t (by omega) h2]
        exact (hPav i i.isLt _ (by dsimp only; omega)).1
      · rw [hR_zone3 i t (by omega)]
        exact hQ_notW i _ (by dsimp only; omega)
  have hR_diff : ∀ (i₁ i₂ : Fin s), i₁ ≠ i₂ →
      ∀ (t₁ t₂ : Fin (2 * k + 1)), 0 < t₁.val → 0 < t₂.val → Rleg i₁ t₁ ≠ Rleg i₂ t₂ := by
    let zone : (i : Fin s) → Fin (2 * k + 1) → Nat := fun i t =>
      if t.val < ℓ i then 0 else if t.val < ℓ i + 2 * step i then 1 else 2
    have hmemU : ∀ (i : Fin s) (t : Fin (2 * k + 1)),
        (zone i t = 0 → Rleg i t ∉ Uall) ∧
        (zone i t = 1 → Rleg i t ∈ Uall ∧ Rleg i t ∉ U₀) ∧
        (zone i t = 2 → Rleg i t ∈ U₀) := by
      intro i t
      by_cases h1 : t.val < ℓ i
      · have hz : zone i t = 0 := by simp only [zone, h1, ↓reduceIte]
        refine ⟨fun _ h => ?_, fun h => (by rw [hz] at h; cases h), fun h => (by rw [hz] at h; cases h)⟩
        have heq : Rleg i t = θ (legPathPt ℓ i ⟨t.val, by omega⟩) := by
          simp only [Rleg, AB, concatPath, A, show t.val ≤ ℓ i + 2 * step i by omega,
            show t.val ≤ ℓ i by omega, ↓reduceDIte]
        exact hθav _ (hθ_nonleaf i ⟨t.val, by omega⟩ h1) (Finset.mem_union_right _ (heq ▸ h))
      · by_cases h2 : t.val < ℓ i + 2 * step i
        · have hz : zone i t = 1 := by simp only [zone, h1, h2, ↓reduceIte]
          refine ⟨fun h => (by rw [hz] at h; cases h), fun _ => ?_, fun h => (by rw [hz] at h; cases h)⟩
          rw [hR_zone2 i t (by omega) h2]
          exact ⟨hP_mem_Uall i _, (hPav i i.isLt _ (by dsimp only; omega)).2⟩
        · have hz : zone i t = 2 := by simp only [zone, h1, h2, ↓reduceIte]
          refine ⟨fun h => (by rw [hz] at h; cases h), fun h => (by rw [hz] at h; cases h), fun _ => ?_⟩
          rw [hR_zone3 i t (by omega)]; exact hQ_mem_U₀ i _
    intro i₁ i₂ hne t₁ t₂ ht1 ht2 heq
    have hz1 := hmemU i₁ t₁; have hz2 := hmemU i₂ t₂
    have hz_eq : zone i₁ t₁ = zone i₂ t₂ := by
      by_cases a0 : zone i₁ t₁ = 0 <;> by_cases b0 : zone i₂ t₂ = 0
      · omega
      · by_cases b1 : zone i₂ t₂ = 1
        · exact (hz1.1 a0 (heq ▸ (hz2.2.1 b1).1)).elim
        · have b2 : zone i₂ t₂ = 2 := by dsimp only [zone] at b0 b1 ⊢; split_ifs at b0 b1 ⊢ <;> omega
          exact (hz1.1 a0 (heq ▸ Finset.mem_union_left _ (hz2.2.2 b2))).elim
      · by_cases a1 : zone i₁ t₁ = 1
        · exact (hz2.1 b0 (heq.symm ▸ (hz1.2.1 a1).1)).elim
        · have a2 : zone i₁ t₁ = 2 := by dsimp only [zone] at a0 a1 ⊢; split_ifs at a0 a1 ⊢ <;> omega
          exact (hz2.1 b0 (heq.symm ▸ Finset.mem_union_left _ (hz1.2.2 a2))).elim
      · by_cases a1 : zone i₁ t₁ = 1 <;> by_cases b1 : zone i₂ t₂ = 1
        · omega
        · have b2 : zone i₂ t₂ = 2 := by dsimp only [zone] at b0 b1 ⊢; split_ifs at b0 b1 ⊢ <;> omega
          exact ((hz1.2.1 a1).2 (heq ▸ hz2.2.2 b2)).elim
        · have a2 : zone i₁ t₁ = 2 := by dsimp only [zone] at a0 a1 ⊢; split_ifs at a0 a1 ⊢ <;> omega
          exact ((hz2.2.1 b1).2 (heq.symm ▸ hz1.2.2 a2)).elim
        · dsimp only [zone] at a0 a1 b0 b1 ⊢; split_ifs at a0 a1 b0 b1 ⊢ <;> omega
    by_cases h1a : t₁.val < ℓ i₁
    · have h1b : t₂.val < ℓ i₂ := by
        by_contra hnb
        simp only [zone, h1a, hnb, ↓reduceIte] at hz_eq
        split_ifs at hz_eq
      have e1 : Rleg i₁ t₁ = θ (legPathPt ℓ i₁ ⟨t₁.val, by omega⟩) := by
        simp only [Rleg, AB, concatPath, A, show t₁.val ≤ ℓ i₁ + 2 * step i₁ by omega,
          show t₁.val ≤ ℓ i₁ by omega, ↓reduceDIte]
      have e2 : Rleg i₂ t₂ = θ (legPathPt ℓ i₂ ⟨t₂.val, by omega⟩) := by
        simp only [Rleg, AB, concatPath, A, show t₂.val ≤ ℓ i₂ + 2 * step i₂ by omega,
          show t₂.val ≤ ℓ i₂ by omega, ↓reduceDIte]
      rw [e1, e2] at heq
      have hpt := (spiderPt_eq_iff (len := ℓ) _ _).1 (hθcopy.2 heq)
      rcases hpt with ⟨h0, _⟩ | ⟨hi, _⟩
      · dsimp only at h0; omega
      · exact hne hi
    · by_cases h2a : t₁.val < ℓ i₁ + 2 * step i₁
      · have h1b : ¬ t₂.val < ℓ i₂ := by
          intro hb; simp only [zone, h1a, h2a, hb, ↓reduceIte] at hz_eq; omega
        have h2b : t₂.val < ℓ i₂ + 2 * step i₂ := by
          by_contra hb; simp only [zone, h1a, h2a, h1b, hb, ↓reduceIte] at hz_eq; omega
        rw [hR_zone2 i₁ t₁ (by omega) h2a, hR_zone2 i₂ t₂ (by omega) h2b] at heq
        exact hPdisj i₁ i₂ i₁.isLt i₂.isLt hne _ _ (by dsimp only; omega) (by dsimp only; omega) heq
      · have h2b : ℓ i₂ + 2 * step i₂ ≤ t₂.val := by
          by_contra hb; push Not at hb
          by_cases h1b : t₂.val < ℓ i₂
          · simp only [zone, h1a, h2a, h1b, ↓reduceIte] at hz_eq; omega
          · simp only [zone, h1a, h2a, h1b, hb, ↓reduceIte] at hz_eq; omega
        rw [hR_zone3 i₁ t₁ (by omega), hR_zone3 i₂ t₂ h2b] at heq
        exact hQ_disj i₁ i₂ hne _ _ heq
  -- Assemble the final spider map `ψ`.
  let ψ : Tk.V → H.V
    | .inl () => θ (.inl ())
    | .inr ⟨i, r⟩ => Rleg i ⟨r.val + 1, by have := r.isLt; dsimp only at this; omega⟩
  have hθc_side : H.side (θ (.inl ())) = false := hθcopy.1.1 (.inl ())
  refine ⟨ψ, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro (⟨⟩ | ⟨i, r⟩)
    · exact hθc_side
    · rw [isSimplePath_side (hR_path i) hθc_side ⟨r.val + 1, by have := r.isLt; dsimp only at this; omega⟩]
      change pathSide false (r.val + 1) = if r.val % 2 = 1 then false else true
      rcases Nat.mod_two_eq_zero_or_one r.val with h | h
      · have h1 : (r.val + 1) % 2 = 1 := by omega
        simp only [pathSide, h, h1]; decide
      · have h1 : (r.val + 1) % 2 = 0 := by omega
        simp only [pathSide, h, h1]; decide
  · intro x y hxy
    rcases x with ⟨⟩ | ⟨i₁, r₁⟩ <;> rcases y with ⟨⟩ | ⟨i₂, r₂⟩
    · exact hxy.elim
    · have hr0 : r₂.val = 0 := hxy
      have hadj := (hR_path i₂).2.2.2 ⟨0, by omega⟩
      have h0 : Rleg i₂ (⟨0, by omega⟩ : Fin (2 * k)).castSucc = θ (.inl ()) := (hR_path i₂).2.1
      have h1 : (⟨0, by omega⟩ : Fin (2 * k)).succ = ⟨r₂.val + 1, by have := r₂.isLt; dsimp only at this; omega⟩ :=
        Fin.ext (by dsimp only [Fin.val_succ]; omega)
      rw [h0, h1] at hadj; exact hadj
    · have hr0 : r₁.val = 0 := hxy
      have hadj := ((hR_path i₁).2.2.2 ⟨0, by omega⟩).symm
      have h0 : Rleg i₁ (⟨0, by omega⟩ : Fin (2 * k)).castSucc = θ (.inl ()) := (hR_path i₁).2.1
      have h1 : (⟨0, by omega⟩ : Fin (2 * k)).succ = ⟨r₁.val + 1, by have := r₁.isLt; dsimp only at this; omega⟩ :=
        Fin.ext (by dsimp only [Fin.val_succ]; omega)
      rw [h0, h1] at hadj; exact hadj
    · rcases hxy with ⟨hij, h⟩; dsimp only at hij h; subst hij; rcases h with h | h
      · have hr1 := r₁.isLt; have hr2 := r₂.isLt; dsimp only at hr1 hr2
        have hadj := (hR_path i₁).2.2.2 ⟨r₁.val + 1, by omega⟩
        have e1 : (⟨r₁.val + 1, by omega⟩ : Fin (2 * k)).castSucc = ⟨r₁.val + 1, by omega⟩ := rfl
        have e2 : (⟨r₁.val + 1, by omega⟩ : Fin (2 * k)).succ = ⟨r₂.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_succ]; omega)
        rw [e1, e2] at hadj; exact hadj
      · have hr1 := r₁.isLt; have hr2 := r₂.isLt; dsimp only at hr1 hr2
        have hadj := ((hR_path i₁).2.2.2 ⟨r₂.val + 1, by omega⟩).symm
        have e1 : (⟨r₂.val + 1, by omega⟩ : Fin (2 * k)).castSucc = ⟨r₂.val + 1, by omega⟩ := rfl
        have e2 : (⟨r₂.val + 1, by omega⟩ : Fin (2 * k)).succ = ⟨r₁.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_succ]; omega)
        rw [e1, e2] at hadj; exact hadj
  · rintro (⟨⟩ | ⟨i₁, r₁⟩) (⟨⟩ | ⟨i₂, r₂⟩) heq
    · rfl
    · dsimp only [ψ] at heq; rw [← (hR_path i₂).2.1] at heq
      have := congrArg Fin.val ((hR_path i₂).1 heq); dsimp only [Fin.val_zero] at this; omega
    · dsimp only [ψ] at heq; rw [← (hR_path i₁).2.1] at heq
      have := congrArg Fin.val ((hR_path i₁).1 heq); dsimp only [Fin.val_zero] at this; omega
    · dsimp only [ψ] at heq
      by_cases hij : i₁ = i₂
      · subst hij
        have := congrArg Fin.val ((hR_path i₁).1 heq); dsimp only at this
        congr 2; exact Fin.ext (by omega)
      · exact (hR_diff i₁ i₂ hij _ _ (by dsimp only; omega) (by dsimp only; omega) heq).elim
  · intro i
    have : (⟨2 * k - 1 + 1, by omega⟩ : Fin (2 * k + 1)) = Fin.last (2 * k) :=
      Fin.ext (by dsimp only [Fin.val_last]; omega)
    simpa only [ψ, this] using (hR_path i).2.2.1
  · rintro (⟨⟩ | ⟨i, r⟩) hnl
    · have : Rleg ⟨0, by omega⟩ 0 = θ (.inl ()) := (hR_path ⟨0, by omega⟩).2.1
      rw [show ψ (.inl ()) = θ (.inl ()) from rfl, ← this]
      exact hR_notW ⟨0, by omega⟩ 0 (Nat.mul_pos (by omega) hk)
    · have hlt : r.val + 1 < 2 * k := by
        by_contra hge
        apply hnl
        exact (spiderTree_isLeaf_iff hs (fun _ => by omega) false _).2
          ⟨i, by congr 2; exact Fin.ext (by have := r.isLt; dsimp only at this ⊢; omega)⟩
      exact hR_notW i ⟨r.val + 1, by have := r.isLt; dsimp only at this; omega⟩ hlt

/-- **Lemma 7** (`lem:targets`): given a member `φ` of an `η`-robust spider family `F'` on
`spiderTree s ℓ false` (with `ℓ i + ℓ j > 2k` for `i ≠ j`) and even mark distances
`max(0, 2 ℓ i - 2k) ≤ d i ≤ ℓ i`, there exist `h` copies of `spiderTree s (fun _ => 2k) false`
in `H` whose leaves equal the marked vertices and whose interiors are pairwise disjoint. -/
theorem lem_targets (H : Host) {s k h η : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k)
    {ℓ d : Fin s → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ 2 * k)
    (hℓ_sum : ∀ i j, i ≠ j → 2 * k < ℓ i + ℓ j)
    (hd_even : ∀ i, Even (d i)) (hd_lo : ∀ i, 2 * ℓ i ≤ 2 * k + d i) (hd_hi : ∀ i, d i ≤ ℓ i)
    {F' : Finset ((spiderTree s ℓ false).V → H.V)}
    (hR : IsRobust H (spiderTree s ℓ false) η F')
    {φ : (spiderTree s ℓ false).V → H.V} (hφ : φ ∈ F')
    (hη : h * (1 + s * (2 * k)) + 1 ≤ η) :
    ∃ sp : Fin h → (spiderTree s (fun _ => 2 * k) false).V → H.V,
      (∀ r, IsCopy H (spiderTree s (fun _ => 2 * k) false) (sp r)) ∧
      (∀ r (i : Fin s), sp r (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) =
        φ (spiderPt ℓ i (d i) (hd_hi i))) ∧
      ∀ r₁ r₂, r₁ ≠ r₂ → ∀ u₁ u₂,
        ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u₁ →
        ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u₂ →
        sp r₁ u₁ ≠ sp r₂ u₂ := by
  classical
  let Tk := spiderTree s (fun _ => 2 * k) false
  have hcardTk : Fintype.card Tk.V = 1 + s * (2 * k) := by
    simp [Tk, Fintype.card_sigma, Fintype.card_fin]
  have hrec : ∀ (m : ℕ), m ≤ h →
      ∃ sp : Fin m → Tk.V → H.V,
        (∀ r, IsCopy H Tk (sp r)) ∧
        (∀ r (i : Fin s), sp r (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) =
          φ (spiderPt ℓ i (d i) (hd_hi i))) ∧
        ∀ r₁ r₂, r₁ ≠ r₂ → ∀ u₁ u₂, ¬ Tk.IsLeaf u₁ → ¬ Tk.IsLeaf u₂ → sp r₁ u₁ ≠ sp r₂ u₂ := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨sp, hcopy, hleaf, hdisj⟩ := ih (by omega)
      let W : Finset H.V := Finset.univ.biUnion fun r : Fin m =>
        (Finset.univ.filter fun u : Tk.V => ¬ Tk.IsLeaf u).image (sp r)
      have hW_card : W.card ≤ m * (1 + s * (2 * k)) :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
            (by rw [Finset.card_univ, hcardTk]))).trans (by simp))
      have hW_bd : W.card + s * (2 * k) + 1 ≤ η := by
        have : m * (1 + s * (2 * k)) + (1 + s * (2 * k)) = (m + 1) * (1 + s * (2 * k)) := by ring
        have : (m + 1) * (1 + s * (2 * k)) ≤ h * (1 + s * (2 * k)) := Nat.mul_le_mul_right _ hm
        omega
      obtain ⟨ψ, hψc, hψl, hψw⟩ :=
        lem_targets_single H hs hk hℓ hℓ_sum hd_even hd_lo hd_hi hR hφ hW_bd
      refine ⟨Fin.snoc sp ψ, ?_, ?_, ?_⟩
      · intro r; refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last]; exact hψc
        · intro r'; simp only [Fin.snoc_castSucc]; exact hcopy r'
      · intro r i; refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last]; exact hψl i
        · intro r'; simp only [Fin.snoc_castSucc]; exact hleaf r' i
      · intro r₁ r₂ hne u₁ u₂ hu₁ hu₂
        revert hne
        refine Fin.lastCases ?_ (fun r₁' => ?_) r₁
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun r₂' _ => ?_) r₂
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          intro heq
          exact hψw u₁ hu₁ (by rw [heq]; exact Finset.mem_biUnion.2 ⟨r₂', Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₂⟩)⟩)
        · refine Fin.lastCases (fun _ => ?_) (fun r₂' hne' => ?_) r₂
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro heq
            exact hψw u₂ hu₂ (by rw [← heq]; exact Finset.mem_biUnion.2 ⟨r₁', Finset.mem_univ _,
              Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₁⟩)⟩)
          · simp only [Fin.snoc_castSucc]
            exact hdisj r₁' r₂' (fun h => hne' (congrArg Fin.castSucc h)) u₁ u₂ hu₁ hu₂
  exact hrec h le_rfl

/-! ## Section 6: Theorem 3 (`theorem_inc`) and Theorem 2 (`theorem_simple`) -/

/-- Pick one spider from `lem_targets` whose interior avoids a set `U` of size `< h`. -/
private lemma exists_target_spider_avoid {H : Host} {s k h : ℕ}
    {sp : Fin h → (spiderTree s (fun _ => 2 * k) false).V → H.V}
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ u₁ u₂,
      ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u₁ →
      ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u₂ →
      sp r₁ u₁ ≠ sp r₂ u₂)
    {U : Finset H.V} (hU : U.card < h) :
    ∃ r : Fin h, ∀ u, ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u → sp r u ∉ U := by
  by_contra hall; push Not at hall
  let bad : Fin h → H.V := fun r => sp r (hall r).choose
  have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin h)), bad r ∈ U := fun r _ => (hall r).choose_spec.2
  have hinj : Set.InjOn bad ((Finset.univ : Finset (Fin h)) : Set (Fin h)) := by
    intro r₁ _ r₂ _ heq
    by_contra hne
    exact hdisj r₁ r₂ hne _ _ (hall r₁).choose_spec.1 (hall r₂).choose_spec.1 heq
  have hle := Finset.card_le_card_of_injOn bad hmaps hinj
  simp at hle; omega

/-- Selecting an ordered `s`-subset of legs from a `Q`-spider via a strictly monotone map
`g : Fin s ↪o Fin Q` and truncating leg `i` to length `ℓ i ≤ 2k`. -/
private def subSpiderInc {Q s k : ℕ} (g : Fin s → Fin Q) {ℓ : Fin s → ℕ}
    (hℓ : ∀ i, ℓ i ≤ 2 * k) :
    (Unit ⊕ Σ i : Fin s, Fin (ℓ i)) → (Unit ⊕ Σ _j : Fin Q, Fin (2 * k))
  | .inl () => .inl ()
  | .inr ⟨i, ⟨r, hr⟩⟩ => .inr ⟨g i, ⟨r, lt_of_lt_of_le hr (hℓ i)⟩⟩

private lemma subSpiderInc_injective {Q s k : ℕ} {g : Fin s → Fin Q} (hg : Function.Injective g)
    {ℓ : Fin s → ℕ} (hℓ : ∀ i, ℓ i ≤ 2 * k) :
    Function.Injective (subSpiderInc g hℓ) := by
  rintro (⟨⟩ | ⟨i₁, ⟨r₁, hr₁⟩⟩) (⟨⟩ | ⟨i₂, ⟨r₂, hr₂⟩⟩) heq
  · rfl
  · cases heq
  · cases heq
  · have hs := Sum.inr.inj heq
    have hi : i₁ = i₂ := hg (congrArg Sigma.fst hs); subst hi
    have hr := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs).2)
    dsimp at hr; subst hr; rfl

private lemma subSpiderInc_adj_iff {Q s k : ℕ} {g : Fin s → Fin Q} (hg : Function.Injective g)
    {ℓ : Fin s → ℕ} (hℓ : ∀ i, ℓ i ≤ 2 * k)
    (x y : Unit ⊕ Σ i : Fin s, Fin (ℓ i)) :
    (spiderGraph Q (fun _ => 2 * k)).Adj (subSpiderInc g hℓ x) (subSpiderInc g hℓ y) ↔
      (spiderGraph s ℓ).Adj x y := by
  rcases x with ⟨⟩ | ⟨i₁, ⟨r₁, hr₁⟩⟩ <;> rcases y with ⟨⟩ | ⟨i₂, ⟨r₂, hr₂⟩⟩ <;>
    simp [subSpiderInc, spiderGraph, hg.eq_iff]

private lemma subSpiderInc_side {Q s k : ℕ} (g : Fin s → Fin Q) {ℓ : Fin s → ℕ}
    (hℓ : ∀ i, ℓ i ≤ 2 * k) (s₀ : Bool) (x : Unit ⊕ Σ i : Fin s, Fin (ℓ i)) :
    (spiderTree Q (fun _ => 2 * k) s₀).side (subSpiderInc g hℓ x) = (spiderTree s ℓ s₀).side x := by
  rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩ <;> rfl

/-- Greedy assembly of `(subdivision (incidenceMultigraph Hhyp) (2k)).Copy H.graph` from a
point representation and robust homogeneous `s`-spiders witnessing every edge. -/
private lemma exists_inc_copy_of_homogeneous {V E : Type} [Fintype V] [Fintype E]
    {s k h η Q : ℕ} (Hhyp : Hypergraph V E s) (H : Host)
    (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hh : Fintype.card V + Fintype.card E * (1 + s * (2 * k)) ≤ h)
    (hη : h * (1 + s * (2 * k)) + 1 ≤ η)
    {ℓ d : Fin s → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ 2 * k)
    (hℓ_sum : ∀ i j, i ≠ j → 2 * k < ℓ i + ℓ j)
    (hd_even : ∀ i, Even (d i)) (hd_lo : ∀ i, 2 * ℓ i ≤ 2 * k + d i) (hd_hi : ∀ i, d i ≤ ℓ i)
    {F' : Finset ((spiderTree s ℓ false).V → H.V)}
    (hR : IsRobust H (spiderTree s ℓ false) η F')
    {S : Finset (Fin Q)}
    (ψ : (spiderTree Q (fun _ => 2 * k) false).V → H.V)
    (hS : ∀ A : Finset (Fin Q), (hA : A.card = s) → A ⊆ S →
      ψ ∘ subSpiderInc (fun i => (A.orderIsoOfFin hA i).1) (fun i => (hℓ i).2) ∈ F')
    (rep : V → H.V) (hrep_inj : Function.Injective rep)
    (hedge : ∀ e : E, ∃ (g : Fin s ↪o Fin Q) (π : Fin s ≃ { v : V // v ∈ Hhyp.inc e }),
      (∀ i, g i ∈ S) ∧
      ∀ i, ψ (spiderPt (fun _ => 2 * k) (g i) (d i) (by have := (hℓ i).2; have := hd_hi i; omega)) =
        rep (π i).1) :
    Nonempty ((subdivision (incidenceMultigraph Hhyp) (2 * k)).Copy H.graph) := by
  classical
  let Tk := spiderTree s (fun _ => 2 * k) false
  have hcardTk : Fintype.card Tk.V = 1 + s * (2 * k) := by
    simp [Tk, Fintype.card_sigma, Fintype.card_fin]
  let eE : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let πof : (e : E) → Fin s ≃ { v : V // v ∈ Hhyp.inc e } := fun e => (hedge e).choose_spec.choose
  have hcand : ∀ e : E,
      ∃ cand : Fin h → Tk.V → H.V,
        (∀ r, IsCopy H Tk (cand r)) ∧
        (∀ r (i : Fin s), cand r (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) = rep (πof e i).1) ∧
        ∀ r₁ r₂, r₁ ≠ r₂ → ∀ u₁ u₂, ¬ Tk.IsLeaf u₁ → ¬ Tk.IsLeaf u₂ → cand r₁ u₁ ≠ cand r₂ u₂ := by
    intro e
    set g := (hedge e).choose
    have hgS := (hedge e).choose_spec.choose_spec.1
    have hgre := (hedge e).choose_spec.choose_spec.2
    let A : Finset (Fin Q) := Finset.univ.image g
    have hAc : A.card = s := by
      rw [Finset.card_image_of_injective _ g.injective]; simp
    have hAS : A ⊆ S := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx; exact hgS i
    have hord : ∀ i : Fin s, (A.orderIsoOfFin hAc i).1 = g i := by
      let f₁ : Fin s → Fin Q := fun t => (A.orderIsoOfFin hAc t).1
      have hcard_lt : ∀ (f : Fin s → Fin Q), StrictMono f → (∀ t, f t ∈ A) →
          (∀ x ∈ A, ∃ t, f t = x) → ∀ t : Fin s, (A.filter fun x => x < f t).card = t.val := by
        intro f hmf hfA hsurj t
        have heq : A.filter (fun x => x < f t) =
            (Finset.univ.filter fun j : Fin s => j.val < t.val).image f := by
          ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hxA, hxt⟩
            obtain ⟨j, rfl⟩ := hsurj x hxA
            exact ⟨j, by
              by_contra hge
              exact not_lt_of_ge (hmf.monotone (show t ≤ j from by omega)) hxt, rfl⟩
          · rintro ⟨j, hjt, rfl⟩
            exact ⟨hfA j, hmf (show j < t from hjt)⟩
        rw [heq, Finset.card_image_of_injective _ hmf.injective]
        have hbij : (Finset.univ.filter fun j : Fin s => j.val < t.val).card =
            (Finset.range t.val).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.1 hm) t.isLt⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hc1 : ∀ t, (A.filter fun x => x < f₁ t).card = t.val :=
        hcard_lt f₁ (fun a b h => (A.orderIsoOfFin hAc).strictMono h)
          (fun t => (A.orderIsoOfFin hAc t).2)
          (fun x hx => ⟨(A.orderIsoOfFin hAc).symm ⟨x, hx⟩,
            congrArg Subtype.val ((A.orderIsoOfFin hAc).apply_symm_apply ⟨x, hx⟩)⟩)
      have hc2 : ∀ t, (A.filter fun x => x < g t).card = t.val :=
        hcard_lt g g.strictMono (fun t => Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun x hx => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx; exact ⟨t, rfl⟩)
      have hsub_lt : ∀ {x y : Fin Q}, x ∈ A → y ∈ A → x < y →
          (A.filter fun z => z < x).card < (A.filter fun z => z < y).card :=
        fun {x _} hx _ hxy => Finset.card_lt_card
          ⟨fun z hz => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
              lt_trans (Finset.mem_filter.1 hz).2 hxy⟩,
            fun h => lt_irrefl x (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hx, hxy⟩))).2⟩
      intro i
      have e1 := hc1 i; have e2 := hc2 i
      rcases lt_trichotomy (f₁ i) (g i) with hlt | heq | hgt
      · have := hsub_lt (A.orderIsoOfFin hAc i).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hlt
        dsimp only [f₁] at e1; omega
      · exact heq
      · have := hsub_lt (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (A.orderIsoOfFin hAc i).2 hgt
        dsimp only [f₁] at e1; omega
    have hmemF : ψ ∘ subSpiderInc g (fun i => (hℓ i).2) ∈ F' := by
      convert hS A hAc hAS using 2
      funext x; rcases x with ⟨⟩ | ⟨i, ⟨r, hr⟩⟩
      · rfl
      · simp [subSpiderInc, hord i]
    obtain ⟨cand, hc, hl, hd⟩ :=
      lem_targets H hs hk hℓ hℓ_sum hd_even hd_lo hd_hi hR hmemF hη
    refine ⟨cand, hc, fun r i => ?_, hd⟩
    rw [hl r i]
    have hpt : subSpiderInc g (fun i => (hℓ i).2) (spiderPt ℓ i (d i) (hd_hi i)) =
        spiderPt (fun _ => 2 * k) (g i) (d i) (by have := (hℓ i).2; have := hd_hi i; omega) := by
      dsimp [spiderPt]; split_ifs <;> rfl
    exact (congrArg ψ hpt).trans (hgre i)
  have hrep_card : (Finset.univ.image rep).card ≤ Fintype.card V :=
    Finset.card_image_le.trans (by simp)
  have hpick : ∀ (m : ℕ) (hm : m ≤ Fintype.card E),
      ∃ sp : Fin m → Tk.V → H.V,
        (∀ r, IsCopy H Tk (sp r)) ∧
        (∀ r (i : Fin s), sp r (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) =
          rep (πof (eE ⟨r.val, by have := r.isLt; omega⟩) i).1) ∧
        (∀ r u, ¬ Tk.IsLeaf u → sp r u ∉ Finset.univ.image rep) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → ∀ u₁ u₂, ¬ Tk.IsLeaf u₁ → ¬ Tk.IsLeaf u₂ → sp r₁ u₁ ≠ sp r₂ u₂) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
        fun r => r.elim0, fun r => r.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨sp, hsc, hsl, hsr, hsd⟩ := ih (by omega)
      let U : Finset H.V := Finset.univ.image rep ∪
        Finset.univ.biUnion fun r : Fin m =>
          (Finset.univ.filter fun u : Tk.V => ¬ Tk.IsLeaf u).image (sp r)
      have hU_card : U.card < h := by
        let Uprev : Finset H.V := Finset.univ.biUnion fun r : Fin m =>
          (Finset.univ.filter fun u : Tk.V => ¬ Tk.IsLeaf u).image (sp r)
        have h1 : U.card ≤ (Finset.univ.image rep).card + Uprev.card :=
          Finset.card_union_le (Finset.univ.image rep) Uprev
        have h2 : Uprev.card ≤ m * (1 + s * (2 * k)) :=
          Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ =>
            Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
              (by rw [Finset.card_univ, hcardTk]))).trans (by simp))
        have h3 : (m + 1) * (1 + s * (2 * k)) ≤ Fintype.card E * (1 + s * (2 * k)) :=
          Nat.mul_le_mul_right _ hm
        have h4 : (m + 1) * (1 + s * (2 * k)) = m * (1 + s * (2 * k)) + (1 + s * (2 * k)) := by ring
        omega
      obtain ⟨cand, hcc, hcl, hcd⟩ := hcand (eE ⟨m, hm⟩)
      obtain ⟨r₀, hr₀⟩ := exists_target_spider_avoid hcd hU_card
      refine ⟨Fin.snoc sp (cand r₀), ?_, ?_, ?_, ?_⟩
      · intro r; refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last]; exact hcc r₀
        · intro r'; simp only [Fin.snoc_castSucc]; exact hsc r'
      · intro r i; refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last, Fin.val_last]; exact hcl r₀ i
        · intro r'; simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hsl r' i
      · intro r u hu
        refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.snoc_last]; exact fun h => hr₀ u hu (Finset.mem_union_left _ h)
        · intro r'; simp only [Fin.snoc_castSucc]; exact hsr r' u hu
      · intro r₁ r₂ hne u₁ u₂ hu₁ hu₂
        revert hne
        refine Fin.lastCases ?_ (fun r₁' => ?_) r₁
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun r₂' _ => ?_) r₂
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          intro heq
          exact hr₀ u₁ hu₁ (by rw [heq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r₂', Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₂⟩)⟩))
        · refine Fin.lastCases (fun _ => ?_) (fun r₂' hne' => ?_) r₂
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro heq
            exact hr₀ u₂ hu₂ (by rw [← heq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r₁', Finset.mem_univ _,
              Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₁⟩)⟩))
          · simp only [Fin.snoc_castSucc]
            exact hsd r₁' r₂' (fun h => hne' (congrArg Fin.castSucc h)) u₁ u₂ hu₁ hu₂
  obtain ⟨sp, hsc, hsl, hsr, hsd⟩ := hpick (Fintype.card E) le_rfl
  let spE : E → Tk.V → H.V := fun e => sp (eE.symm e)
  have hspE_c : ∀ e, IsCopy H Tk (spE e) := fun e => hsc _
  have hspE_l : ∀ e (i : Fin s), spE e (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) = rep (πof e i).1 := by
    intro e i
    have hcongr : ∀ {e₁ e₂ : E}, e₁ = e₂ → (πof e₁ i).1 = (πof e₂ i).1 := by rintro e₁ _ rfl; rfl
    exact (hsl (eE.symm e) i).trans (congrArg rep (hcongr (by simp)))
  have hspE_r : ∀ e u, ¬ Tk.IsLeaf u → spE e u ∉ Finset.univ.image rep := fun e => hsr _
  have hspE_d : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ u₁ u₂, ¬ Tk.IsLeaf u₁ → ¬ Tk.IsLeaf u₂ → spE e₁ u₁ ≠ spE e₂ u₂ :=
    fun e₁ e₂ h => hsd _ _ (fun he => h (eE.symm.injective he))
  have hnl_c : ¬ Tk.IsLeaf (.inl ()) := by
    intro h; obtain ⟨_, hi⟩ := (spiderTree_isLeaf_iff hs (fun _ => by omega) false _).1 h; cases hi
  have hnl_t : ∀ (i : Fin s) (t : Fin (2 * k - 1)),
      ¬ Tk.IsLeaf (.inr ⟨i, ⟨2 * k - 2 - t.val, by dsimp only; omega⟩⟩) := by
    intro i t h
    obtain ⟨j, hj⟩ := (spiderTree_isLeaf_iff hs (fun _ => by omega) false _).1 h
    have hs' := Sum.inr.inj hj
    have hij : i = j := congrArg Sigma.fst hs'; subst hij
    have hv := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs').2)
    dsimp only at hv; omega
  let fmap : (V ⊕ E) ⊕ ({ p : E × V // p.2 ∈ Hhyp.inc p.1 } × Fin (2 * k - 1)) → H.V
    | .inl (.inl v) => rep v
    | .inl (.inr e) => spE e (.inl ())
    | .inr (⟨(e, v), hve⟩, t) =>
        spE e (.inr ⟨(πof e).symm ⟨v, hve⟩, ⟨2 * k - 2 - t.val, by dsimp only; omega⟩⟩)
  have hfmap_inj : Function.Injective fmap := by
    have hsp_eq : ∀ {e₁ e₂ : E} {u₁ u₂ : Tk.V}, ¬ Tk.IsLeaf u₁ → ¬ Tk.IsLeaf u₂ →
        spE e₁ u₁ = spE e₂ u₂ → e₁ = e₂ ∧ u₁ = u₂ := by
      intro e₁ e₂ u₁ u₂ h1 h2 heq
      have he : e₁ = e₂ := by by_contra hne; exact hspE_d e₁ e₂ hne u₁ u₂ h1 h2 heq
      subst he; exact ⟨rfl, (hspE_c e₁).2 heq⟩
    rintro ((v₁ | e₁) | ⟨⟨⟨e₁, v₁⟩, hv₁⟩, t₁⟩) ((v₂ | e₂) | ⟨⟨⟨e₂, v₂⟩, hv₂⟩, t₂⟩) heq
    · exact congrArg (Sum.inl ∘ Sum.inl) (hrep_inj heq)
    · dsimp only [fmap] at heq
      exact (hspE_r e₂ (.inl ()) hnl_c (by rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · dsimp only [fmap] at heq
      exact (hspE_r e₂ _ (hnl_t _ _) (by rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · dsimp only [fmap] at heq
      exact (hspE_r e₁ (.inl ()) hnl_c (by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (hsp_eq hnl_c hnl_c heq).1
    · rcases hsp_eq hnl_c (hnl_t _ _) heq with ⟨_, hu⟩; cases hu
    · dsimp only [fmap] at heq
      exact (hspE_r e₁ _ (hnl_t _ _) (by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · rcases hsp_eq (hnl_t _ _) hnl_c heq with ⟨_, hu⟩; cases hu
    · rcases hsp_eq (hnl_t _ _) (hnl_t _ _) heq with ⟨rfl, hu⟩
      have hs' := Sum.inr.inj hu
      have hi := (πof e₁).symm.injective (congrArg Sigma.fst hs')
      have hv : v₁ = v₂ := congrArg Subtype.val hi
      subst hv
      have ht := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 hs').2)
      dsimp only at ht
      have ht1 := t₁.isLt; have ht2 := t₂.isLt
      have ht' : t₁ = t₂ := Fin.ext (by omega)
      subst ht'; rfl
  refine ⟨⟨⟨fmap, ?_⟩, hfmap_inj⟩⟩
  rintro ((v | e) | ⟨⟨⟨e, v⟩, hv⟩, t⟩) ((v' | e') | ⟨⟨⟨e', v'⟩, hv'⟩, t'⟩) hadj
  · exact hadj.elim
  · exact hadj.elim
  · rcases hadj with ⟨hvv, ht0⟩ | ⟨hve, _⟩
    · dsimp only [incidenceMultigraph] at hvv
      have hv_eq : v = v' := Sum.inl.inj hvv; subst v
      have hadj' : Tk.graph.Adj (.inr ⟨(πof e').symm ⟨v', hv'⟩, ⟨2 * k - 1, by dsimp only; omega⟩⟩)
          (.inr ⟨(πof e').symm ⟨v', hv'⟩, ⟨2 * k - 2 - t'.val, by dsimp only; omega⟩⟩) :=
        ⟨rfl, Or.inr (by dsimp only; omega)⟩
      have hres := (hspE_c e').1.2 _ _ hadj'
      simpa only [fmap, hspE_l, Equiv.apply_symm_apply] using hres
    · cases hve
  · exact hadj.elim
  · exact hadj.elim
  · rcases hadj with ⟨hev, _⟩ | ⟨hee, ht2⟩
    · cases hev
    · dsimp only [incidenceMultigraph] at hee
      have he_eq : e = e' := Sum.inr.inj hee; subst e
      have hadj' : Tk.graph.Adj (.inl ())
          (.inr ⟨(πof e').symm ⟨v', hv'⟩, ⟨2 * k - 2 - t'.val, by dsimp only; omega⟩⟩) := by
        change 2 * k - 2 - t'.val = 0; omega
      exact (hspE_c e').1.2 _ _ hadj'
  · rcases hadj with ⟨hvv, ht0⟩ | ⟨hve, _⟩
    · dsimp only [incidenceMultigraph] at hvv
      have hv_eq : v' = v := Sum.inl.inj hvv; subst v'
      have hadj' : Tk.graph.Adj (.inr ⟨(πof e).symm ⟨v, hv⟩, ⟨2 * k - 2 - t.val, by dsimp only; omega⟩⟩)
          (.inr ⟨(πof e).symm ⟨v, hv⟩, ⟨2 * k - 1, by dsimp only; omega⟩⟩) :=
        ⟨rfl, Or.inl (by dsimp only; omega)⟩
      have hres := (hspE_c e).1.2 _ _ hadj'
      simpa only [fmap, hspE_l, Equiv.apply_symm_apply] using hres
    · cases hve
  · rcases hadj with ⟨hev, _⟩ | ⟨hee, ht2⟩
    · cases hev
    · dsimp only [incidenceMultigraph] at hee
      have he_eq : e' = e := Sum.inr.inj hee; subst e'
      have hadj' : Tk.graph.Adj
          (.inr ⟨(πof e).symm ⟨v, hv⟩, ⟨2 * k - 2 - t.val, by dsimp only; omega⟩⟩) (.inl ()) := by
        change 2 * k - 2 - t.val = 0; omega
      exact (hspE_c e).1.2 _ _ hadj'
  · rcases hadj with ⟨hp, hstep⟩
    cases hp
    refine (hspE_c e).1.2 _ _ ⟨rfl, ?_⟩
    have ht1 := t.isLt; have ht2 := t'.isLt
    dsimp only; rcases hstep with h | h <;> omega

/-- Extracting the point representation and edge-aligned monotone selections from a
homogeneous `(2|V| + 1)`-spider, covering both the `s`-partite case and the `L = 2` case. -/
private lemma exists_rep_and_edges {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    {s k Q : ℕ} (Hhyp : Hypergraph V E s) (H : Host)
    (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hApex : Hhyp.HasApex) (hNoIso : ∀ v : V, ∃ e : E, v ∈ Hhyp.inc e)
    (hCase : 2 * k = 2 ∨ Hhyp.IsPartite)
    {ℓ : Fin s → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ 2 * k)
    (hℓ_sum : ∀ i j, i ≠ j → 2 * k < ℓ i + ℓ j)
    {S : Finset (Fin Q)} (hSc : S.card = 2 * Fintype.card V + 1)
    {ψ : (spiderTree Q (fun _ => 2 * k) false).V → H.V} (hψ_inj : Function.Injective ψ) :
    let d : Fin s → ℕ := fun i => 2 * (ℓ i / 2)
    (∀ i, Even (d i) ∧ 2 * ℓ i ≤ 2 * k + d i ∧ d i ≤ ℓ i) ∧
    ∃ (rep : V → H.V), Function.Injective rep ∧
      ∀ e : E, ∃ (g : Fin s ↪o Fin Q) (π : Fin s ≃ { v : V // v ∈ Hhyp.inc e }),
        (∀ i, g i ∈ S) ∧
        ∀ i, ψ (spiderPt (fun _ => 2 * k) (g i) (d i) (by have := (hℓ i).2; dsimp only [d]; omega)) =
          rep (π i).1 := by
  classical
  set d : Fin s → ℕ := fun i => 2 * (ℓ i / 2)
  have hd_ok : ∀ i, Even (d i) ∧ 2 * ℓ i ≤ 2 * k + d i ∧ d i ≤ ℓ i := fun i =>
    ⟨⟨ℓ i / 2, by dsimp [d]; omega⟩, by have := (hℓ i).2; dsimp [d]; omega, by dsimp [d]; omega⟩
  refine ⟨hd_ok, ?_⟩
  let p := Fintype.card V
  let w : Fin (2 * p + 1) → Fin Q := fun t => (S.orderIsoOfFin hSc t).1
  have hw_mono : StrictMono w := fun a b h => (S.orderIsoOfFin hSc).strictMono h
  have hw_inj : Function.Injective w := hw_mono.injective
  have hw_mem : ∀ t, w t ∈ S := fun t => (S.orderIsoOfFin hSc t).2
  obtain ⟨apex, hapex⟩ := hApex
  rcases hCase with hL2 | ⟨col, hcol⟩
  · -- Case 2: `L = 2` (`k = 1`), arbitrary apex hypergraph.
    have hk1 : k = 1 := by omega
    subst hk1
    have hp2 : 2 ≤ p := by
      obtain ⟨e₀⟩ := ‹Nonempty E›
      have := Finset.card_le_univ (Hhyp.inc e₀)
      rw [Hhyp.uniform e₀] at this
      dsimp only [p]; omega
    by_cases hall2 : ∀ i : Fin s, ℓ i = 2
    · -- All leg lengths equal `2`, so `d i = 2`.
      have hd2 : ∀ i : Fin s, d i = 2 := fun i => by simp [d, hall2 i]
      let eV : V ≃ Fin p := Fintype.equivFin V
      let rep : V → H.V := fun v => ψ (spiderPt (fun _ => 2 * 1) (w ⟨(eV v).val, by have := (eV v).isLt; omega⟩) 2 le_rfl)
      have hrep_inj : Function.Injective rep := by
        intro u v heq
        have hpt := (spiderPt_eq_iff (len := fun _ => 2 * 1) _ _).1 (hψ_inj heq)
        rcases hpt with ⟨h0, _⟩ | ⟨hw', _⟩
        · omega
        · exact eV.injective (Fin.ext (by have := congrArg Fin.val (hw_inj hw'); simpa using this))
      refine ⟨rep, hrep_inj, fun e => ?_⟩
      let Be : Finset (Fin p) := (Hhyp.inc e).image eV
      have hBec : Be.card = s := by
        rw [Finset.card_image_of_injective _ eV.injective, Hhyp.uniform e]
      let ord := Be.orderIsoOfFin hBec
      let g : Fin s ↪o Fin Q := OrderEmbedding.ofStrictMono
        (fun i => w ⟨(ord i).1.val, by have := (ord i).1.isLt; omega⟩)
        (fun a b hab => hw_mono (by exact Fin.mk_lt_mk.2 (ord.strictMono hab)))
      let πfun : Fin s → { v : V // v ∈ Hhyp.inc e } := fun i =>
        ⟨eV.symm (ord i).1, by
          obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (ord i).2
          rwa [← hve, Equiv.symm_apply_apply]⟩
      have hπ_inj : Function.Injective πfun := fun a b hab =>
        ord.injective (Subtype.ext (eV.symm.injective (congrArg Subtype.val hab)))
      let π : Fin s ≃ { v : V // v ∈ Hhyp.inc e } := Equiv.ofBijective πfun
        ((Fintype.bijective_iff_injective_and_card πfun).2 ⟨hπ_inj, by
          simp [Fintype.card_coe, Hhyp.uniform e]⟩)
      refine ⟨g, π, fun i => hw_mem _, fun i => ?_⟩
      simp only [show 2 * (ℓ i / 2) = 2 from hd2 i, rep, π, Equiv.ofBijective_apply, πfun,
        Equiv.apply_symm_apply]; rfl
    · -- Exactly one `i₀` has `ℓ i₀ = 1` (`d i₀ = 0`); all other `i` have `ℓ i = 2` (`d i = 2`).
      push Not at hall2
      obtain ⟨i₀, hi₀_ne⟩ := hall2
      have hi₀1 : ℓ i₀ = 1 := by have := hℓ i₀; omega
      have hoth2 : ∀ i : Fin s, i ≠ i₀ → ℓ i = 2 := by
        intro i hne; have := hℓ i; have := hℓ_sum i i₀ hne; omega
      have hd_i0 : d i₀ = 0 := by simp [d, hi₀1]
      have hd_oth : ∀ i : Fin s, i ≠ i₀ → d i = 2 := fun i hne => by simp [d, hoth2 i hne]
      let V' := { v : V // v ≠ apex }
      have hV'c : Fintype.card V' = p - 1 := Fintype.card_subtype_compl (fun v => v = apex) |>.trans
        (by simp [p])
      let eV : V' ≃ Fin (p - 1) := (Fintype.equivFin V').trans (finCongr hV'c)
      let rep : V → H.V := fun v =>
        if hv : v = apex then ψ (.inl ())
        else ψ (spiderPt (fun _ => 2 * 1) (w ⟨2 * (eV ⟨v, hv⟩).val + 1, by
          have := (eV ⟨v, hv⟩).isLt; omega⟩) 2 le_rfl)
      have hrep_inj : Function.Injective rep := by
        intro u v heq
        dsimp only [rep] at heq
        split_ifs at heq with hu hv hv
        · exact hu.trans hv.symm
        · have := hψ_inj heq; simp [spiderPt] at this
        · have := hψ_inj heq; simp [spiderPt] at this
        · have hpt := (spiderPt_eq_iff (len := fun _ => 2 * 1) _ _).1 (hψ_inj heq)
          rcases hpt with ⟨h0, _⟩ | ⟨hw', _⟩
          · omega
          · have hval := congrArg Fin.val (hw_inj hw'); dsimp only at hval
            have huv : eV ⟨u, hu⟩ = eV ⟨v, hv⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (eV.injective huv)
      refine ⟨rep, hrep_inj, fun e => ?_⟩
      let Se : Finset V' := Finset.univ.filter fun v : V' => v.1 ∈ Hhyp.inc e
      have hSec : Se.card = s - 1 := by
        have hbij : Se.card = ((Hhyp.inc e).erase apex).card :=
          Finset.card_bij (fun v _ => v.1)
            (fun v hv => Finset.mem_erase.2 ⟨v.2, (Finset.mem_filter.1 hv).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, (Finset.mem_erase.1 hv).1⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_erase.1 hv).2⟩, rfl⟩)
        rw [hbij, Finset.card_erase_of_mem (hapex e), Hhyp.uniform e]
      let Be : Finset (Fin (p - 1)) := Se.image eV
      have hBec : Be.card = s - 1 := by rw [Finset.card_image_of_injective _ eV.injective, hSec]
      let ord := Be.orderIsoOfFin hBec
      let q : Fin (s - 1) → ℕ := fun t => (ord t).1.val
      have hq_lt : ∀ t, q t < p - 1 := fun t => (ord t).1.isLt
      have hq_mono : StrictMono q := fun a b h => ord.strictMono h
      let gidx : Fin s → ℕ := fun i =>
        if h1 : i.val < i₀.val then 2 * q ⟨i.val, by have := i₀.isLt; omega⟩ + 1
        else if h2 : i.val = i₀.val then
          if h0 : i₀.val = 0 then 0 else 2 * q ⟨i₀.val - 1, by have := i₀.isLt; omega⟩ + 2
        else 2 * q ⟨i.val - 1, by have := i.isLt; omega⟩ + 1
      have hgidx_lt : ∀ i : Fin s, gidx i < 2 * p + 1 := by
        intro i; dsimp only [gidx]
        split_ifs with h1 h2 h0
        · have := hq_lt ⟨i.val, by have := i₀.isLt; omega⟩; omega
        · omega
        · have := hq_lt ⟨i₀.val - 1, by have := i₀.isLt; omega⟩; omega
        · have := hq_lt ⟨i.val - 1, by have := i.isLt; omega⟩; omega
      have hgidx_mono : StrictMono gidx := by
        intro a b hab
        have hlt : a.val < b.val := hab
        have haL := a.isLt; have hbL := b.isLt; have hiL := i₀.isLt
        by_cases ha1 : a.val < i₀.val
        · have ga : gidx a = 2 * q ⟨a.val, by omega⟩ + 1 := by simp only [gidx, ha1, ↓reduceDIte]
          by_cases hb1 : b.val < i₀.val
          · have gb : gidx b = 2 * q ⟨b.val, by omega⟩ + 1 := by simp only [gidx, hb1, ↓reduceDIte]
            have := hq_mono (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) (Fin.mk_lt_mk.2 hlt)
            omega
          · by_cases hb2 : b.val = i₀.val
            · have hi0 : i₀.val ≠ 0 := by omega
              have gb : gidx b = 2 * q ⟨i₀.val - 1, by omega⟩ + 2 := by
                simp only [gidx, hb2, hi0, lt_irrefl, ↓reduceDIte]
              have := hq_mono.monotone (a := ⟨a.val, by omega⟩) (b := ⟨i₀.val - 1, by omega⟩)
                (Fin.mk_le_mk.2 (by omega))
              omega
            · have gb : gidx b = 2 * q ⟨b.val - 1, by omega⟩ + 1 := by
                simp only [gidx, hb1, hb2, ↓reduceDIte]
              have := hq_mono (a := ⟨a.val, by omega⟩) (b := ⟨b.val - 1, by omega⟩)
                (Fin.mk_lt_mk.2 (by omega))
              omega
        · have hb1 : ¬ b.val < i₀.val := by omega
          have hb2 : b.val ≠ i₀.val := by omega
          have gb : gidx b = 2 * q ⟨b.val - 1, by omega⟩ + 1 := by
            simp only [gidx, hb1, hb2, ↓reduceDIte]
          by_cases ha2 : a.val = i₀.val
          · by_cases h0 : i₀.val = 0
            · have ga : gidx a = 0 := by simp only [gidx, ha2, h0, lt_irrefl, ↓reduceDIte]
              omega
            · have ga : gidx a = 2 * q ⟨i₀.val - 1, by omega⟩ + 2 := by
                simp only [gidx, ha2, h0, lt_irrefl, ↓reduceDIte]
              have := hq_mono (a := ⟨i₀.val - 1, by omega⟩) (b := ⟨b.val - 1, by omega⟩)
                (Fin.mk_lt_mk.2 (by omega))
              omega
          · have ga : gidx a = 2 * q ⟨a.val - 1, by omega⟩ + 1 := by
              simp only [gidx, ha1, ha2, ↓reduceDIte]
            have := hq_mono (a := ⟨a.val - 1, by omega⟩) (b := ⟨b.val - 1, by omega⟩)
              (Fin.mk_lt_mk.2 (by omega))
            omega
      let g : Fin s ↪o Fin Q := OrderEmbedding.ofStrictMono
        (fun i => w ⟨gidx i, hgidx_lt i⟩)
        (fun a b hab => hw_mono (Fin.mk_lt_mk.2 (hgidx_mono hab)))
      have hord_mem : ∀ t : Fin (s - 1), (eV.symm (ord t).1).1 ∈ Hhyp.inc e := by
        intro t
        obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (ord t).2
        rw [← hve, Equiv.symm_apply_apply]; exact (Finset.mem_filter.1 hv).2
      let πfun : Fin s → { v : V // v ∈ Hhyp.inc e } := fun i =>
        if h1 : i.val < i₀.val then ⟨(eV.symm (ord ⟨i.val, by have := i₀.isLt; omega⟩).1).1, hord_mem _⟩
        else if h2 : i.val = i₀.val then ⟨apex, hapex e⟩
        else ⟨(eV.symm (ord ⟨i.val - 1, by have := i.isLt; omega⟩).1).1, hord_mem _⟩
      have hπ_inj : Function.Injective πfun := by
        intro a b hab
        have hval := congrArg Subtype.val hab
        dsimp only [πfun] at hval
        split_ifs at hval with ha1 hb1 hb2 ha2 hb1 hb2 hb1 hb2
        · have := congrArg Fin.val (ord.injective (Subtype.ext (eV.symm.injective (Subtype.ext hval))))
          dsimp at this; exact Fin.ext this
        · exact ((eV.symm _).2 hval).elim
        · have := congrArg Fin.val (ord.injective (Subtype.ext (eV.symm.injective (Subtype.ext hval))))
          dsimp at this; omega
        · exact ((eV.symm _).2 hval.symm).elim
        · exact Fin.ext (by omega)
        · exact ((eV.symm _).2 hval.symm).elim
        · have := congrArg Fin.val (ord.injective (Subtype.ext (eV.symm.injective (Subtype.ext hval))))
          dsimp at this; omega
        · exact ((eV.symm _).2 hval).elim
        · have := congrArg Fin.val (ord.injective (Subtype.ext (eV.symm.injective (Subtype.ext hval))))
          dsimp at this; exact Fin.ext (by omega)
      let π : Fin s ≃ { v : V // v ∈ Hhyp.inc e } := Equiv.ofBijective πfun
        ((Fintype.bijective_iff_injective_and_card πfun).2 ⟨hπ_inj, by
          simp [Fintype.card_coe, Hhyp.uniform e]⟩)
      refine ⟨g, π, fun i => hw_mem _, fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi
        simp only [show 2 * (ℓ i / 2) = 0 from hd_i0, spiderPt_zero, π, Equiv.ofBijective_apply,
          πfun, lt_irrefl, ↓reduceDIte, rep]
      · have hne : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
        by_cases h1 : i.val < i₀.val
        · have hna := (eV.symm (ord ⟨i.val, by have := i₀.isLt; omega⟩).1).2
          have hgi : g i = w ⟨2 * q ⟨i.val, by have := i₀.isLt; omega⟩ + 1, by
              have := hq_lt ⟨i.val, by have := i₀.isLt; omega⟩; omega⟩ := by
            change w ⟨gidx i, hgidx_lt i⟩ = _
            exact congrArg w (Fin.ext (by simp only [gidx, h1, ↓reduceDIte]))
          simp only [show 2 * (ℓ i / 2) = 2 from hd_oth i hi, hgi, π, Equiv.ofBijective_apply,
            πfun, h1, ↓reduceDIte, rep, hna, q]
          exact congrArg (fun x => ψ (spiderPt (fun _ => 2 * 1) (w x) 2 le_rfl))
            (Fin.ext (congrArg (fun x : Fin (p - 1) => 2 * x.val + 1) (eV.apply_symm_apply _).symm))
        · have hna := (eV.symm (ord ⟨i.val - 1, by have := i.isLt; omega⟩).1).2
          have hgi : g i = w ⟨2 * q ⟨i.val - 1, by have := i.isLt; omega⟩ + 1, by
              have := hq_lt ⟨i.val - 1, by have := i.isLt; omega⟩; omega⟩ := by
            change w ⟨gidx i, hgidx_lt i⟩ = _
            exact congrArg w (Fin.ext (by simp only [gidx, h1, hne, ↓reduceDIte]))
          simp only [show 2 * (ℓ i / 2) = 2 from hd_oth i hi, hgi, π, Equiv.ofBijective_apply,
            πfun, h1, hne, ↓reduceDIte, rep, hna, q]
          exact congrArg (fun x => ψ (spiderPt (fun _ => 2 * 1) (w x) 2 le_rfl))
            (Fin.ext (congrArg (fun x : Fin (p - 1) => 2 * x.val + 1) (eV.apply_symm_apply _).symm))
  · -- Case 1: `Hhyp` is `s`-partite.
    let σ : Fin s ≃ Fin s :=
      if h : ∃ i₀ : Fin s, ℓ i₀ = 1 then Equiv.swap (col apex) h.choose else Equiv.refl _
    let col' : V → Fin s := fun v => σ (col v)
    have hcol' : ∀ e c, ∃! v, v ∈ Hhyp.inc e ∧ col' v = c := by
      intro e c
      obtain ⟨v, ⟨hve, hvc⟩, huniq⟩ := hcol e (σ.symm c)
      refine ⟨v, ⟨hve, by simp [col', hvc]⟩, fun u hu => huniq u ⟨hu.1, ?_⟩⟩
      exact σ.injective (by simpa [col'] using hu.2)
    have hapex_one : ∀ i : Fin s, ℓ i = 1 → col' apex = i := by
      intro i hi
      have hex : ∃ i₀ : Fin s, ℓ i₀ = 1 := ⟨i, hi⟩
      have heq : hex.choose = i := by
        by_contra hne
        have := hℓ_sum hex.choose i hne
        have := hex.choose_spec; omega
      simp [col', σ, hex, heq]
    have hcol'_apex : ∀ v : V, col' v = col' apex → v = apex := by
      intro v hv
      obtain ⟨e, hve⟩ := hNoIso v
      obtain ⟨u, _, huniq⟩ := hcol' e (col' apex)
      exact (huniq v ⟨hve, hv⟩).trans (huniq apex ⟨hapex e, rfl⟩).symm
    let eV : V ≃ Fin p := Fintype.equivFin V
    let ltV : V → V → Prop := fun u v => col' u < col' v ∨ (col' u = col' v ∧ eV u < eV v)
    have hltV_trans : ∀ {a b c}, ltV a b → ltV b c → ltV a c := by
      rintro a b c (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩
    have hltV_irrefl : ∀ a, ¬ ltV a a := fun a h => by
      rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    let rank : V → ℕ := fun v => (Finset.univ.filter fun u => ltV u v).card
    have hrank_lt : ∀ v : V, rank v < p := by
      intro v; dsimp only [rank]
      refine (Finset.card_lt_card (s := Finset.univ.filter fun u => ltV u v) (t := Finset.univ)
        ⟨Finset.subset_univ _, fun h => hltV_irrefl v
          (Finset.mem_filter.1 (h (Finset.mem_univ v))).2⟩).trans_eq Finset.card_univ
    have hrank_mono : ∀ {u v : V}, ltV u v → rank u < rank v := by
      intro u v huv
      refine Finset.card_lt_card ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hltV_trans (Finset.mem_filter.1 hx).2 huv⟩, fun h => hltV_irrefl u
        (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩))).2⟩
    have hrank_inj : Function.Injective rank := by
      intro u v heq
      by_contra hne
      rcases lt_trichotomy (col' u) (col' v) with hc | hc | hc
      · exact ne_of_lt (hrank_mono (Or.inl hc)) heq
      · rcases lt_or_gt_of_ne (fun h => hne (eV.injective h)) with he | he
        · exact ne_of_lt (hrank_mono (Or.inr ⟨hc, he⟩)) heq
        · exact ne_of_gt (hrank_mono (Or.inr ⟨hc.symm, he⟩)) heq
      · exact ne_of_gt (hrank_mono (Or.inl hc)) heq
    let rep : V → H.V := fun v =>
      ψ (spiderPt (fun _ => 2 * k) (w ⟨rank v, by have := hrank_lt v; omega⟩) (d (col' v))
        (by have := (hℓ (col' v)).2; dsimp only [d]; omega))
    have hrep_inj : Function.Injective rep := by
      intro u v heq
      have hpt := (spiderPt_eq_iff (len := fun _ => 2 * k) _ _).1 (hψ_inj heq)
      rcases hpt with ⟨hu0, hv0⟩ | ⟨hw', _⟩
      · have hu1 : ℓ (col' u) = 1 := by have := (hℓ (col' u)).1; dsimp [d] at hu0; omega
        have hv1 : ℓ (col' v) = 1 := by have := (hℓ (col' v)).1; dsimp [d] at hv0; omega
        exact (hcol'_apex u (hapex_one _ hu1).symm).trans (hcol'_apex v (hapex_one _ hv1).symm).symm
      · exact hrank_inj (by have := congrArg Fin.val (hw_inj hw'); simpa using this)
    refine ⟨rep, hrep_inj, fun e => ?_⟩
    let pick : Fin s → V := fun i => (hcol' e i).choose
    have hpick_mem : ∀ i, pick i ∈ Hhyp.inc e := fun i => (hcol' e i).choose_spec.1.1
    have hpick_col : ∀ i, col' (pick i) = i := fun i => (hcol' e i).choose_spec.1.2
    let g : Fin s ↪o Fin Q := OrderEmbedding.ofStrictMono
      (fun i => w ⟨rank (pick i), by have := hrank_lt (pick i); omega⟩)
      (fun a b hab => hw_mono (Fin.mk_lt_mk.2 (hrank_mono (Or.inl (by rwa [hpick_col, hpick_col])))))
    let π : Fin s ≃ { v : V // v ∈ Hhyp.inc e } :=
      { toFun := fun i => ⟨pick i, hpick_mem i⟩
        invFun := fun v => col' v.1
        left_inv := fun i => hpick_col i
        right_inv := fun v => Subtype.ext ((hcol' e (col' v.1)).choose_spec.2 v.1 ⟨v.2, rfl⟩).symm }
    refine ⟨g, π, fun i => hw_mem _, fun i => ?_⟩
    simp only [rep, π, Equiv.coe_fn_mk, hpick_col]; rfl

/-- Core extremal theorem under the additional hypothesis that `Hhyp` has no isolated points. -/
private lemma theorem_inc_no_iso {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    {s k : ℕ} (Hhyp : Hypergraph V E s)
    (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hApex : Hhyp.HasApex) (hNoIso : ∀ v : V, ∃ e : E, v ∈ Hhyp.inc e)
    (hCase : 2 * k = 2 ∨ Hhyp.IsPartite) :
    ∃ (d₀ C₁ : ℝ), 0 < d₀ ∧ 0 < C₁ ∧
      ∀ {m : ℕ} (H : Host), d₀ ≤ H.b →
        IsEmpty ((subdivision (incidenceMultigraph Hhyp) (2 * k)).Copy H.graph) →
        (Finset.univ.filter fun v : H.V => H.side v = false).card ≤ m →
        treeNorm H (spiderTree s (fun _ => 2 * k) false) ≤ C₁ * (m : ℝ) ^ s := by
  classical
  let L := 2 * k
  let u := Fintype.card V
  let v := Fintype.card E
  have hu : 1 ≤ u := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have := Hhyp.uniform e₀ ▸ Finset.card_le_univ (Hhyp.inc e₀)
    dsimp only [u]; omega
  have hv : 1 ≤ v := Fintype.card_pos
  have hus : s ≤ u := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have := Hhyp.uniform e₀ ▸ Finset.card_le_univ (Hhyp.inc e₀)
    simpa [u] using this
  let h := u + v * (1 + s * L)
  have hh1 : u + v + v * s * (L - 1) ≤ h := by
    have : v * s * (L - 1) ≤ v * (s * L) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le L 1))
    dsimp [h]; rw [Nat.mul_add, mul_one]; omega
  have hh2 : u + v * (1 + s * L) ≤ h := le_rfl
  let c := (lensList s L).length
  have hc1 : 1 ≤ c := by dsimp only [c]; rw [length_lensList]; exact card_validLens_pos (by omega)
  let r := 2 * u + 1
  obtain ⟨Q, hRam⟩ := hypergraph_ramsey s c r hc1
  have hrQ : r ≤ Q := by
    obtain ⟨S, hSc, _⟩ := hRam (fun _ => ⟨0, hc1⟩)
    have := hSc ▸ Finset.card_le_univ S
    simpa [Fintype.card_fin] using this
  have hsQ : s ≤ Q := by omega
  let η := max (h * (1 + s * L) + 1) (max (h * L + L + 1) (2 * (s * L) ^ 2))
  have hη_tgt : h * (1 + s * L) + 1 ≤ η := le_max_left _ _
  have hη_str : h * L + L + 1 ≤ η := (le_max_left _ _).trans (le_max_right _ _)
  have hη_rob : 2 * (s * L) ^ 2 ≤ η := (le_max_right _ _).trans (le_max_right _ _)
  have hη_robL : 2 * L ^ 2 ≤ η := le_trans (by
    have h1 : L ≤ s * L := Nat.le_mul_of_pos_left L (by omega)
    have := Nat.mul_le_mul h1 h1; rw [← sq, ← sq] at this; omega) hη_rob
  let TQ := spiderTree Q (fun _ => L) false
  let Ts := spiderTree s (fun _ => L) false
  let c₀ : ℝ := 1 / (4 * (Q.choose s : ℝ))
  have hQch_pos : (0 : ℝ) < (Q.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsQ
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let Ninit : ℝ := (s * s * (L + 1) : ℝ) * ((L + 1) * (L + 1) : ℝ)
  have hNinit_nn : 0 ≤ Ninit := by dsimp [Ninit]; positivity
  let δ : ℝ := c₀ / (4 * (Ninit + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let Ainit : ℝ := ((Fintype.card Ts.V).choose 2 : ℝ) + Ninit * (2 * maxPathExtPairs L * (η : ℝ))
  have hMpe_nn : 0 ≤ maxPathExtPairs L := Finset.sum_nonneg fun _ _ => by positivity
  have hAinit_nn : 0 ≤ Ainit := by dsimp [Ainit]; positivity
  let d₀ : ℝ := max 1 (max (2 * ((Fintype.card TQ.V).choose 2 : ℝ))
    (max (((u + v).choose 2 : ℝ) / δ ^ (u * v))
      (max (4 * Ainit / c₀) (2 * spiderLossFactor s L * (η : ℝ) / c₀))))
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C₁ : ℝ := threshold η (s * L) / c₀
  have hη1 : 1 ≤ η := le_trans (by omega : 1 ≤ h * (1 + s * L) + 1) hη_tgt
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, threshold]; positivity
  refine ⟨d₀, C₁, hd₀_pos, hC₁_pos, fun {m} H hb hno hM_card => ?_⟩
  obtain ⟨F', Sfin, Sbad, hF'rob, hF'emp, hSfin_sub, hSfin_light, hSbad_mem, hloss⟩ :=
    spider_deletion_process H (L := L) hs (by omega) hη_rob
  let S₀ := spiderInitFam H s L η
  let Uncol : Finset (Ts.V → H.V) := (sideHomFinset H Ts).filter fun φ =>
    ∀ ℓ (hℓ : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L), spiderPrefixMap (ℓ' := ℓ) (fun i => (hℓ i).2) φ ∉ F' ℓ
  -- Every injective `Q`-spider has an uncoloured `s`-subset.
  let subA : (A : Finset (Fin Q)) → A.card = s → (TQ.V → H.V) → (Ts.V → H.V) :=
    fun A hA ψ => ψ ∘ subSpiderInc (fun i => (A.orderIsoOfFin hA i).1) (fun _ => le_rfl)
  have hex_uncol : ∀ ψ ∈ (sideHomFinset H TQ).filter Function.Injective,
      ∃ (A : Finset (Fin Q)) (hA : A.card = s), subA A hA ψ ∈ Uncol := by
    intro ψ hψ
    rcases Finset.mem_filter.1 hψ with ⟨hψh, hψinj⟩
    have hψhom : IsSideHom H TQ ψ := (Finset.mem_filter.1 hψh).2
    by_contra hall; push Not at hall
    have hF_congr : ∀ {ℓ₁ ℓ₂ : Fin s → ℕ}, ℓ₁ = ℓ₂ →
        ∀ (h1 : ∀ i, ℓ₁ i ≤ L) (h2 : ∀ i, ℓ₂ i ≤ L) {φ},
          spiderPrefixMap h1 φ ∈ F' ℓ₁ → spiderPrefixMap h2 φ ∈ F' ℓ₂ := by
      rintro ℓ₁ _ rfl h1 h2 φ hf; exact hf
    have hcol_ex : ∀ (A : Finset (Fin Q)) (hA : A.card = s),
        ∃ t : Fin c,
          let ℓ := (lensList s L)[t.val]'(t.isLt)
          spiderPrefixMap (fun i => (mem_lensList.1 (List.getElem_mem t.isLt) i).2)
            (subA A hA ψ) ∈ F' ℓ := by
      intro A hA
      have hna := hall A hA
      have hhomA : IsSideHom H Ts (subA A hA ψ) := by
        let g : Fin s → Fin Q := fun i => (A.orderIsoOfFin hA i).1
        have hg : Function.Injective g := fun a b hab =>
          (A.orderIsoOfFin hA).injective (Subtype.ext hab)
        exact (isoImage (T₁ := Ts) (T₂ := TQ) (subSpiderInc g (fun _ => le_rfl))
          (subSpiderInc_injective hg _) (subSpiderInc_adj_iff hg _)
          (subSpiderInc_side g _ false)).isSideHom_comp.2 (IsSideHom.restrict _ hψhom)
      simp only [Uncol, Finset.mem_filter, sideHomFinset, Finset.mem_univ, true_and, hhomA] at hna
      push Not at hna
      obtain ⟨ℓ, hℓ, hmem⟩ := hna
      have hℓm : ℓ ∈ lensList s L := mem_lensList.2 hℓ
      refine ⟨⟨(lensList s L).idxOf ℓ, List.idxOf_lt_length_iff.2 hℓm⟩, ?_⟩
      exact hF_congr (List.getElem_idxOf (List.idxOf_lt_length_iff.2 hℓm)).symm _ _ hmem
    let col : Finset (Fin Q) → Fin c := fun A =>
      if h : A.card = s then (hcol_ex A h).choose else ⟨0, hc1⟩
    obtain ⟨S, hSc, t₀, ht₀⟩ := hRam col
    let ℓ₀ := (lensList s L)[t₀.val]'(t₀.isLt)
    have hℓ₀ : ∀ i, 1 ≤ ℓ₀ i ∧ ℓ₀ i ≤ L := mem_lensList.1 (List.getElem_mem t₀.isLt)
    have hS_hit : ∀ A : Finset (Fin Q), (hA : A.card = s) → A ⊆ S →
        ψ ∘ subSpiderInc (fun i => (A.orderIsoOfFin hA i).1) (fun i => (hℓ₀ i).2) ∈ F' ℓ₀ := by
      intro A hA hAS
      have hce : (hcol_ex A hA).choose = t₀ := by simpa [col, hA] using ht₀ A hAS hA
      have hsp := (hcol_ex A hA).choose_spec
      have hsp' : spiderPrefixMap (fun i => (hℓ₀ i).2) (subA A hA ψ) ∈ F' ℓ₀ :=
        hF_congr (by dsimp only [ℓ₀]; congr 1; exact congrArg Fin.val hce) _ _ hsp
      convert hsp' using 1
      funext x; rcases x with ⟨⟩ | ⟨i, ⟨a, ha⟩⟩ <;> rfl
    have hℓ₀_sum : ∀ i j, i ≠ j → 2 * k < ℓ₀ i + ℓ₀ j := by
      by_contra hnot; push Not at hnot
      obtain ⟨A₀, hA₀S, hA₀c⟩ := Finset.exists_subset_card_eq (by rw [hSc]; omega : s ≤ S.card)
      have hne := hS_hit A₀ hA₀c hA₀S
      rw [hF'emp ℓ₀ hℓ₀ hnot] at hne
      exact Finset.notMem_empty _ hne
    obtain ⟨hd_ok, rep, hrep_inj, hedge⟩ :=
      exists_rep_and_edges Hhyp H hs hk hApex hNoIso hCase hℓ₀ hℓ₀_sum hSc hψinj
    exact hno.elim (exists_inc_copy_of_homogeneous Hhyp H hs hk hh2 hη_tgt
      hℓ₀ hℓ₀_sum (fun i => (hd_ok i).1) (fun i => (hd_ok i).2.1) (fun i => (hd_ok i).2.2)
      (hF'rob ℓ₀ hℓ₀) ψ hS_hit rep hrep_inj hedge).some
  -- Lower bound on `prob(Uncol)` via union bound over `Q.choose s` subsets.
  let subSets := (Finset.univ : Finset (Fin Q)).powersetCard s
  have hcovQ : (sideHomFinset H TQ).filter Function.Injective ⊆
      subSets.attach.biUnion fun A =>
        (sideHomFinset H TQ).filter fun ψ => subA A.1 (Finset.mem_powersetCard.1 A.2).2 ψ ∈ Uncol := by
    intro ψ hψ
    obtain ⟨A, hA, hmem⟩ := hex_uncol ψ hψ
    exact Finset.mem_biUnion.2 ⟨⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hA⟩⟩,
      Finset.mem_attach _ _, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hψ).1, hmem⟩⟩
  have hQ_inj_lb : 1 - ((Fintype.card TQ.V).choose 2 : ℝ) / H.b ≤
      famWeight H TQ ((sideHomFinset H TQ).filter Function.Injective) / treeNorm H TQ := by
    have hsplit : famWeight H TQ ((sideHomFinset H TQ).filter Function.Injective) +
        famWeight H TQ ((sideHomFinset H TQ).filter fun φ => ¬ Function.Injective φ) =
        treeNorm H TQ := by
      dsimp [famWeight]; rw [Finset.sum_filter_add_sum_filter_not, ← famWeight, sum_treeWeight_eq_treeNorm]
    have hni := famWeight_not_inj_of_filter_le H TQ
    have hdiv : famWeight H TQ ((sideHomFinset H TQ).filter Function.Injective) / treeNorm H TQ +
        famWeight H TQ ((sideHomFinset H TQ).filter fun φ => ¬ Function.Injective φ) / treeNorm H TQ = 1 := by
      rw [← add_div, hsplit, div_self (treeNorm_ne_zero H TQ)]
    linarith only [hni, hdiv]
  have hQ_rhs_ub : famWeight H TQ ((sideHomFinset H TQ).filter Function.Injective) / treeNorm H TQ ≤
      (Q.choose s : ℝ) * (famWeight H Ts Uncol / treeNorm H Ts) := by
    have hterm : ∀ A ∈ subSets.attach,
        famWeight H TQ ((sideHomFinset H TQ).filter fun ψ =>
          subA A.1 (Finset.mem_powersetCard.1 A.2).2 ψ ∈ Uncol) / treeNorm H TQ ≤
        famWeight H Ts Uncol / treeNorm H Ts := by
      rintro ⟨A, hAm⟩ _
      have hA := (Finset.mem_powersetCard.1 hAm).2
      let g : Fin s → Fin Q := fun i => (A.orderIsoOfFin hA i).1
      have hg : Function.Injective g := fun a b hab =>
        (A.orderIsoOfFin hA).injective (Subtype.ext hab)
      exact famWeight_iso_sub_le (H := H) (T := TQ) (F := sideHomFinset H TQ)
        (isSubtree_image (T₁ := Ts) (T₂ := TQ) (subSpiderInc g (fun _ => le_rfl))
          (subSpiderInc_injective hg _) (subSpiderInc_adj_iff hg _))
        (isoImage (T₁ := Ts) (T₂ := TQ) (subSpiderInc g (fun _ => le_rfl))
          (subSpiderInc_injective hg _) (subSpiderInc_adj_iff hg _) (subSpiderInc_side g _ false))
        (fun φ hφ => (Finset.mem_filter.1 hφ).2) Uncol
    calc _ ≤ (∑ A ∈ subSets.attach, famWeight H TQ _) / treeNorm H TQ :=
          div_le_div_of_nonneg_right ((famWeight_mono hcovQ).trans (famWeight_biUnion_le' _ _ _ _))
            (treeNorm_pos _ _).le
      _ = ∑ A ∈ subSets.attach, famWeight H TQ _ / treeNorm H TQ := Finset.sum_div _ _ _
      _ ≤ ∑ _A ∈ subSets.attach, famWeight H Ts Uncol / treeNorm H Ts := Finset.sum_le_sum hterm
      _ = (Q.choose s : ℝ) * (famWeight H Ts Uncol / treeNorm H Ts) := by
          simp [subSets, Finset.card_powersetCard]
  have hb_Q : 2 * ((Fintype.card TQ.V).choose 2 : ℝ) ≤ H.b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hUncol_lb : 2 * c₀ ≤ famWeight H Ts Uncol / treeNorm H Ts := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - ((Fintype.card TQ.V).choose 2 : ℝ) / H.b := by
      have hq : ((Fintype.card TQ.V).choose 2 : ℝ) / H.b ≤ 1 / 2 := by
        rw [div_le_iff₀ H.hb]; linarith only [hb_Q]
      linarith only [hq]
    have h1 := hhalf.trans (hQ_inj_lb.trans hQ_rhs_ub)
    dsimp [c₀]; rw [show 2 * (1 / (4 * (Q.choose s : ℝ))) = (1 / 2) / (Q.choose s : ℝ) by ring,
      div_le_iff₀' hQch_pos]
    exact h1
  -- Subtract initial exclusions and deletion losses to lower-bound `Sfin`.
  have hU_cov : Uncol ⊆ (sideHomFinset H Ts \ S₀) ∪ (Sbad ∪ Sfin) := by
    intro φ hφ
    rcases Finset.mem_filter.1 hφ with ⟨hφh, hav⟩
    by_cases h0 : φ ∈ S₀
    · refine Finset.mem_union_right _ ?_
      by_cases hf : φ ∈ Sfin
      · exact Finset.mem_union_right _ hf
      · exact Finset.mem_union_left _ (hSbad_mem φ (Finset.mem_sdiff.2 ⟨h0, hf⟩) hav)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hφh, h0⟩)
  have hfree := linkedGraph_bipFree_of_no_inc Hhyp hk hh1 H.graph hno
  have hb_δ : ((u + v).choose 2 : ℝ) / H.b ≤ δ ^ (u * v) := by
    have h1 : ((u + v).choose 2 : ℝ) / δ ^ (u * v) ≤ H.b :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
    rw [div_le_iff₀ H.hb]
    rw [div_le_iff₀ (pow_pos hδ_pos _)] at h1
    linarith only [h1]
  have hinit := spiderInitFam_compl_le H (s := s) hk hu hv hη_str hη_robL hfree hδ_pos.le hb_δ
  have hb_A : 4 * Ainit / c₀ ≤ H.b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  have hinit_sm : famWeight H Ts (sideHomFinset H Ts \ S₀) / treeNorm H Ts ≤ c₀ / 2 := by
    have hA_sm : Ainit / H.b ≤ c₀ / 4 := by
      rw [div_le_iff₀ H.hb]; rw [div_le_iff₀ hc₀_pos] at hb_A; linarith only [hb_A]
    have hN_sm : Ninit * δ ≤ c₀ / 4 := by
      dsimp only [δ]
      have hN1 : (0 : ℝ) < Ninit + 1 := by linarith only [hNinit_nn]
      have hfrac : Ninit / (Ninit + 1) ≤ 1 := by rw [div_le_one hN1]; linarith only [hNinit_nn]
      calc Ninit * (c₀ / (4 * (Ninit + 1))) = (c₀ / 4) * (Ninit / (Ninit + 1)) := by
            have : Ninit + 1 ≠ 0 := hN1.ne'; field_simp
        _ ≤ (c₀ / 4) * 1 := mul_le_mul_of_nonneg_left hfrac (by linarith only [hc₀_pos])
        _ = c₀ / 4 := mul_one _
    have hrew : ((Fintype.card Ts.V).choose 2 : ℝ) / H.b +
        Ninit * (2 * maxPathExtPairs L * (η : ℝ) / H.b + δ) = Ainit / H.b + Ninit * δ := by
      dsimp only [Ainit]; ring
    have hinit' : famWeight H Ts (sideHomFinset H Ts \ S₀) / treeNorm H Ts ≤ Ainit / H.b + Ninit * δ := by
      rw [← hrew]
      simpa only [Ninit, L, Ts, S₀, Nat.cast_mul, Nat.cast_ofNat] using hinit
    linarith only [hinit', hA_sm, hN_sm]
  have hb_L : 2 * spiderLossFactor s L * (η : ℝ) / c₀ ≤ H.b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  have hloss_sm : famWeight H Ts Sbad / treeNorm H Ts ≤ c₀ / 2 := by
    refine hloss.trans ?_
    rw [div_le_iff₀ H.hb]; rw [div_le_iff₀ hc₀_pos] at hb_L; linarith only [hb_L]
  have hSfin_lb : c₀ * treeNorm H Ts ≤ famWeight H Ts Sfin := by
    have hw_cov : famWeight H Ts Uncol ≤
        famWeight H Ts (sideHomFinset H Ts \ S₀) + famWeight H Ts Sbad + famWeight H Ts Sfin := by
      have h1 := famWeight_mono (H := H) (T := Ts) hU_cov
      have h2 := famWeight_union_le' H Ts (sideHomFinset H Ts \ S₀) (Sbad ∪ Sfin)
      have h3 := famWeight_union_le' H Ts Sbad Sfin
      linarith only [h1, h2, h3]
    have hdiv := div_le_div_of_nonneg_right hw_cov (treeNorm_pos H Ts).le
    rw [add_div, add_div] at hdiv
    rw [← le_div_iff₀ (treeNorm_pos H Ts)]
    linarith only [hUncol_lb, hinit_sm, hloss_sm, hdiv]
  -- Upper bound on `famWeight H Ts Sfin` by summing over `≤ m ^ s` leaf vectors in `M`.
  let MH : Finset H.V := Finset.univ.filter fun x => H.side x = false
  let Y : Finset (Ts.Leaf → H.V) := Fintype.piFinset fun _ : Ts.Leaf => MH
  have hmapsY : ∀ φ ∈ Sfin, Ts.leafVec φ ∈ Y := by
    intro φ hφ
    rw [Fintype.mem_piFinset]
    intro x
    obtain ⟨i, hi⟩ := (spiderTree_isLeaf_iff hs (fun _ => by omega) false x.1).1 x.2
    have hhom : IsSideHom H Ts φ :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hSfin_sub hφ)).1).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [BipTree.leafVec, hhom.1 x.1, hi]
    change (if (L - 1) % 2 = 1 then false else true) = false
    simp [L, show (2 * k - 1) % 2 = 1 by omega]
  have hcardLeaf : Fintype.card Ts.Leaf = s := by
    refine Fintype.card_of_bijective (f := fun i : Fin s =>
      (⟨.inr ⟨i, ⟨L - 1, by dsimp only; omega⟩⟩, (spiderTree_isLeaf_iff hs (fun _ => by omega) false _).2 ⟨i, rfl⟩⟩ : Ts.Leaf))
      ⟨fun a b h => congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val h)), fun x => by
        obtain ⟨i, hi⟩ := (spiderTree_isLeaf_iff hs (fun _ => by omega) false x.1).1 x.2
        exact ⟨i, Subtype.ext hi.symm⟩⟩ |>.symm.trans (Fintype.card_fin s)
  have hY_card : (Y.card : ℝ) ≤ (m : ℝ) ^ s := by
    rw [show Y.card = MH.card ^ Fintype.card Ts.Leaf by simp [Y, Fintype.card_piFinset], hcardLeaf]
    exact_mod_cast Nat.pow_le_pow_left hM_card s
  have hSfin_ub : famWeight H Ts Sfin ≤ (m : ℝ) ^ s * threshold η (s * L) := by
    rw [famWeight, ← Finset.sum_fiberwise_of_maps_to hmapsY]
    have hed : Ts.edges = s * L := by simp [Ts, spiderTree_edges]
    calc ∑ y ∈ Y, ∑ φ ∈ Sfin.filter (fun φ => Ts.leafVec φ = y), treeWeight H Ts φ
        ≤ ∑ _y ∈ Y, threshold η (s * L) := Finset.sum_le_sum fun y _ => by
          rw [← hed]; exact (hSfin_light y).le
      _ = (Y.card : ℝ) * threshold η (s * L) := by simp
      _ ≤ (m : ℝ) ^ s * threshold η (s * L) :=
          mul_le_mul_of_nonneg_right hY_card (by dsimp [threshold]; positivity)
  have hcomb := hSfin_lb.trans hSfin_ub
  dsimp [C₁]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
  linarith only [hcomb]

/-- **Theorem 3** (`thm:inc`): for every finite `s`-uniform hypergraph `Hhyp` with an apex
(`s ≥ 2`, nonempty edge set) and every even `L ≥ 2`, if `L = 2` or `Hhyp` is `s`-partite then
`ex(m, n, Inc(Hhyp)^{(L)}) ≤ C (m^{1/2 + (1 - 1/s)/L} √n + n)` for all `1 ≤ m ≤ n`. -/
theorem theorem_inc {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    {s : ℕ} (Hhyp : Hypergraph V E s) (L : ℕ)
    (hs : 2 ≤ s) (hEven : Even L) (hL : 2 ≤ L)
    (hApex : Hhyp.HasApex) (hCase : L = 2 ∨ Hhyp.IsPartite) :
    ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (exBipartite m n (subdivision (incidenceMultigraph Hhyp) L) : ℝ) ≤
        C * ((m : ℝ) ^ ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / (L : ℝ)) * Real.sqrt n + n) := by
  classical
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 hEven
  have hk : 1 ≤ k := by omega
  -- Restrict `Hhyp` to non-isolated vertices `V'`.
  let V' := { v : V // ∃ e : E, v ∈ Hhyp.inc e }
  let H' : Hypergraph V' E s :=
    { inc := fun e => (Hhyp.inc e).subtype (fun v => ∃ e' : E, v ∈ Hhyp.inc e')
      uniform := fun e => by
        rw [Finset.card_subtype, Finset.filter_true_of_mem (fun v hv => ⟨e, hv⟩), Hhyp.uniform e] }
  have hApex' : H'.HasApex := by
    obtain ⟨a, ha⟩ := hApex
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact ⟨⟨a, ⟨e₀, ha e₀⟩⟩, fun e => Finset.mem_subtype.2 (ha e)⟩
  have hNoIso' : ∀ v : V', ∃ e : E, v ∈ H'.inc e := fun ⟨v, e, hve⟩ => ⟨e, Finset.mem_subtype.2 hve⟩
  have hCase' : 2 * k = 2 ∨ H'.IsPartite := hCase.imp_right fun ⟨col, hcol⟩ =>
    ⟨fun v => col v.1, fun e c => by
      obtain ⟨v, ⟨hve, hvc⟩, huniq⟩ := hcol e c
      exact ⟨⟨v, ⟨e, hve⟩⟩, ⟨Finset.mem_subtype.2 hve, hvc⟩,
        fun u hu => Subtype.ext (huniq u.1 ⟨Finset.mem_subtype.1 hu.1, hu.2⟩)⟩⟩
  obtain ⟨d₀, C₁, hd₀_pos, hC₁_pos, hcore⟩ :=
    theorem_inc_no_iso H' hs hk hApex' hNoIso' hCase'
  let Miso : ℕ := Fintype.card V + Fintype.card E +
    Fintype.card { p : E × V // p.2 ∈ Hhyp.inc p.1 } * (2 * k - 1)
  let d₁ : ℝ := max d₀ (Miso : ℝ)
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos (le_max_left _ _)
  let C₂ : ℝ := C₁ * (2 * (4 : ℝ) ^ (2 * k * s - 1))
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let C : ℝ := max (C₂ ^ (1 / ((2 * k * s : ℕ) : ℝ))) (4 * d₁)
  have hC_nn : 0 ≤ C := le_trans (by linarith : (0 : ℝ) ≤ 4 * d₁) (le_max_right _ _)
  refine ⟨C, fun m n hm hmn => ?_⟩
  let exSet : Set ℕ := { r : ℕ | ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    IsBipAdj G ∧ IsEmpty ((subdivision (incidenceMultigraph Hhyp) (2 * k)).Copy G) ∧
      G.edgeSet.ncard = r }
  have hex_ne : exSet.Nonempty := by
    refine ⟨0, ⊥, fun _ _ h => h.elim, ⟨fun c => ?_⟩, by simp⟩
    obtain ⟨a, ha⟩ := hApex
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hadj : (subdivision (incidenceMultigraph Hhyp) (2 * k)).Adj
        (.inl (.inl a)) (.inr (⟨(e₀, a), ha e₀⟩, ⟨0, by omega⟩)) := Or.inl ⟨rfl, rfl⟩
    exact (c.toHom.map_rel' hadj).elim
  have hex_bdd : BddAbove exSet := by
    refine ⟨(Finset.univ : Finset (Sym2 (Fin m ⊕ Fin n))).card, ?_⟩
    rintro r ⟨G, _, _, rfl⟩
    rw [Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite _)]
    exact Finset.card_le_univ _
  obtain ⟨G₀, hbip, hno, hncard⟩ := Nat.sSup_mem hex_ne hex_bdd
  have hex_eq : exBipartite m n (subdivision (incidenceMultigraph Hhyp) (2 * k)) =
      G₀.edgeFinset.card := by
    rw [exBipartite, ← hncard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hex_eq]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmain_nn : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / ((2 * k : ℕ) : ℝ)) * Real.sqrt n :=
    mul_nonneg (Real.rpow_nonneg hmR.le _) (Real.sqrt_nonneg _)
  by_cases hE₀ : G₀.edgeFinset.card = 0
  · rw [hE₀, Nat.cast_zero]; exact mul_nonneg hC_nn (add_nonneg hmain_nn hnR.le)
  have hE₀_pos : 0 < G₀.edgeFinset.card := Nat.pos_of_ne_zero hE₀
  obtain ⟨H, ⟨hcopyH⟩, ha_eq, hb_eq, hE_lt, hb_m, hM_card, _⟩ :=
    prune_bipartite hm hmn G₀ hbip hE₀_pos
  let E₀ : ℝ := (G₀.edgeFinset.card : ℝ)
  have hE₀R : 0 < E₀ := Nat.cast_pos.2 hE₀_pos
  by_cases hb_lt : H.b < d₁
  · have hlin : E₀ ≤ 4 * d₁ * (n : ℝ) := by
      have : E₀ / (4 * (n : ℝ)) < d₁ := hb_eq ▸ hb_lt
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    calc E₀ ≤ 4 * d₁ * (n : ℝ) := hlin
      _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hnR.le
      _ ≤ C * _ := mul_le_mul_of_nonneg_left (by linarith) hC_nn
  · push Not at hb_lt
    have hm_ge : Miso ≤ m := by
      have : (Miso : ℝ) ≤ (m : ℝ) := by linarith [le_max_right d₀ (Miso : ℝ)]
      exact_mod_cast this
    -- Re-attach isolated vertices if a copy of `Inc(H')^{(2k)}` appeared in `H`.
    have hno' : IsEmpty ((subdivision (incidenceMultigraph H') (2 * k)).Copy H.graph) := by
      refine ⟨fun c' => ?_⟩
      let cG := hcopyH.comp c'
      let used : Finset (Fin m ⊕ Fin n) := Finset.univ.image cG
      let Viso := { v : V // ¬ ∃ e : E, v ∈ Hhyp.inc e }
      have hcard_e' : Fintype.card { p : E × V' // p.2 ∈ H'.inc p.1 } =
          Fintype.card { p : E × V // p.2 ∈ Hhyp.inc p.1 } := by
        refine Fintype.card_of_bijective (f := fun p => ⟨(p.1.1, p.1.2.1), Finset.mem_subtype.1 p.2⟩)
          ⟨fun ⟨⟨e₁, ⟨v₁, _⟩⟩, _⟩ ⟨⟨e₂, ⟨v₂, _⟩⟩, _⟩ h => by cases h; rfl,
           fun ⟨⟨e, v⟩, hv⟩ => ⟨⟨(e, ⟨v, ⟨e, hv⟩⟩), Finset.mem_subtype.2 hv⟩, rfl⟩⟩
      have hcard_v : Fintype.card Viso + Fintype.card V' = Fintype.card V := by
        have h1 := Fintype.card_subtype_compl (fun v : V => ∃ e : E, v ∈ Hhyp.inc e)
        have h2 : Fintype.card V' ≤ Fintype.card V := Fintype.card_subtype_le _
        dsimp only [Viso, V'] at h1 h2 ⊢; omega
      have hcard_used : used.card ≤ Fintype.card V' + Fintype.card E +
          Fintype.card { p : E × V // p.2 ∈ Hhyp.inc p.1 } * (2 * k - 1) := by
        refine Finset.card_image_le.trans ?_
        simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard_e']
      have hcard_free : Fintype.card Viso ≤ (Finset.univ \ used).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin]
        dsimp [Miso] at hm_ge; omega
      have emb : Viso ↪ ↑(Finset.univ \ used) :=
        Nonempty.some (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hcard_free))
      let g : (V ⊕ E) ⊕ ({ p : E × V // p.2 ∈ Hhyp.inc p.1 } × Fin (2 * k - 1)) → Fin m ⊕ Fin n
        | .inl (.inl v) => if hv : ∃ e, v ∈ Hhyp.inc e then cG (.inl (.inl ⟨v, hv⟩))
            else (emb ⟨v, hv⟩).1
        | .inl (.inr e) => cG (.inl (.inr e))
        | .inr (⟨(e, v), hv⟩, t) => cG (.inr (⟨(e, ⟨v, ⟨e, hv⟩⟩), Finset.mem_subtype.2 hv⟩, t))
      have hg_inj : Function.Injective g := by
        rintro ((v₁ | e₁) | ⟨⟨⟨e₁, v₁⟩, hv₁⟩, t₁⟩) ((v₂ | e₂) | ⟨⟨⟨e₂, v₂⟩, hv₂⟩, t₂⟩) heq
        · dsimp only [g] at heq
          split_ifs at heq with h1 h2 h2
          · have := cG.injective heq; cases this; rfl
          · exact ((Finset.mem_sdiff.1 (emb ⟨v₂, h2⟩).2).2
              (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
          · exact ((Finset.mem_sdiff.1 (emb ⟨v₁, h1⟩).2).2
              (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
          · have := emb.injective (Subtype.ext heq); cases this; rfl
        · dsimp only [g] at heq; split_ifs at heq with h1
          · cases cG.injective heq
          · exact ((Finset.mem_sdiff.1 (emb ⟨v₁, h1⟩).2).2
              (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        · dsimp only [g] at heq; split_ifs at heq with h1
          · cases cG.injective heq
          · exact ((Finset.mem_sdiff.1 (emb ⟨v₁, h1⟩).2).2
              (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        · dsimp only [g] at heq; split_ifs at heq with h2
          · cases cG.injective heq
          · exact ((Finset.mem_sdiff.1 (emb ⟨v₂, h2⟩).2).2
              (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        · cases cG.injective heq; rfl
        · cases cG.injective heq
        · dsimp only [g] at heq; split_ifs at heq with h2
          · cases cG.injective heq
          · exact ((Finset.mem_sdiff.1 (emb ⟨v₂, h2⟩).2).2
              (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        · cases cG.injective heq
        · cases cG.injective heq; rfl
      refine hno.elim ⟨⟨g, ?_⟩, hg_inj⟩
      rintro ((v | e) | ⟨⟨⟨e, v⟩, hv⟩, t⟩) ((v' | e') | ⟨⟨⟨e', v'⟩, hv'⟩, t'⟩) hadj
      · exact hadj.elim
      · exact hadj.elim
      · rcases hadj with ⟨hvv, ht0⟩ | ⟨hve, _⟩
        · dsimp only [incidenceMultigraph] at hvv
          have hv_eq : v = v' := Sum.inl.inj hvv; subst v
          simp only [g, show ∃ e, v' ∈ Hhyp.inc e from ⟨e', hv'⟩, ↓reduceDIte]
          exact cG.toHom.map_rel' (show (subdivision (incidenceMultigraph H') (2 * k)).Adj
            (.inl (.inl ⟨v', ⟨e', hv'⟩⟩)) (.inr (⟨(e', ⟨v', ⟨e', hv'⟩⟩), Finset.mem_subtype.2 hv'⟩, t'))
            from Or.inl ⟨rfl, ht0⟩)
        · cases hve
      · exact hadj.elim
      · exact hadj.elim
      · rcases hadj with ⟨hev, _⟩ | ⟨hee, ht2⟩
        · cases hev
        · dsimp only [incidenceMultigraph] at hee
          have he_eq : e = e' := Sum.inr.inj hee; subst e
          exact cG.toHom.map_rel' (show (subdivision (incidenceMultigraph H') (2 * k)).Adj
            (.inl (.inr e')) (.inr (⟨(e', ⟨v', ⟨e', hv'⟩⟩), Finset.mem_subtype.2 hv'⟩, t'))
            from Or.inr ⟨rfl, ht2⟩)
      · rcases hadj with ⟨hvv, ht0⟩ | ⟨hve, _⟩
        · dsimp only [incidenceMultigraph] at hvv
          have hv_eq : v' = v := Sum.inl.inj hvv; subst v'
          simp only [g, show ∃ e', v ∈ Hhyp.inc e' from ⟨e, hv⟩, ↓reduceDIte]
          exact cG.toHom.map_rel' (show (subdivision (incidenceMultigraph H') (2 * k)).Adj
            (.inr (⟨(e, ⟨v, ⟨e, hv⟩⟩), Finset.mem_subtype.2 hv⟩, t)) (.inl (.inl ⟨v, ⟨e, hv⟩⟩))
            from Or.inl ⟨rfl, ht0⟩)
        · cases hve
      · rcases hadj with ⟨hev, _⟩ | ⟨hee, ht2⟩
        · cases hev
        · dsimp only [incidenceMultigraph] at hee
          have he_eq : e' = e := Sum.inr.inj hee; subst e'
          exact cG.toHom.map_rel' (show (subdivision (incidenceMultigraph H') (2 * k)).Adj
            (.inr (⟨(e, ⟨v, ⟨e, hv⟩⟩), Finset.mem_subtype.2 hv⟩, t)) (.inl (.inr e))
            from Or.inr ⟨rfl, ht2⟩)
      · rcases hadj with ⟨hp, hstep⟩; cases hp
        exact cG.toHom.map_rel' ⟨rfl, hstep⟩
    -- Combine `treeNorm` bound with `prune_bipartite` equations and take the `2ks`-th root.
    have htn := hcore H ((le_max_left d₀ (Miso : ℝ)).trans hb_lt) hno' hM_card
    have hnorm := treeNorm_spiderTree_even H s k
    have hks : 1 ≤ k * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have h2ks : 2 * k * s = k * s + k * s := by ring
    rw [← Nat.cast_mul, show ((k * s : ℕ) : ℤ) - 1 = ((k * s - 1 : ℕ) : ℤ) by omega, zpow_natCast,
      zpow_natCast, ha_eq, hb_eq] at hnorm
    have hcomb : E₀ / 2 * (E₀ / (4 * (m : ℝ))) ^ (k * s - 1) * (E₀ / (4 * (n : ℝ))) ^ (k * s) ≤
        C₁ * (m : ℝ) ^ s := by
      have h1 : E₀ / 2 * (E₀ / (4 * (m : ℝ))) ^ (k * s - 1) * (E₀ / (4 * (n : ℝ))) ^ (k * s) ≤
          treeNorm H (spiderTree s (fun _ => 2 * k) false) := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_lt.le (by positivity))
          (by positivity)
      exact h1.trans htn
    rw [div_pow, div_pow, mul_pow, mul_pow] at hcomb
    have hden_pos : 0 < 2 * (4 : ℝ) ^ (2 * k * s - 1) * (m : ℝ) ^ (k * s - 1) * (n : ℝ) ^ (k * s) := by
      positivity
    have hrew : E₀ / 2 * (E₀ ^ (k * s - 1) / ((4 : ℝ) ^ (k * s - 1) * (m : ℝ) ^ (k * s - 1))) *
          (E₀ ^ (k * s) / ((4 : ℝ) ^ (k * s) * (n : ℝ) ^ (k * s))) =
        E₀ ^ (2 * k * s) /
          (2 * (4 : ℝ) ^ (2 * k * s - 1) * (m : ℝ) ^ (k * s - 1) * (n : ℝ) ^ (k * s)) := by
      have hEe : E₀ * E₀ ^ (k * s - 1) * E₀ ^ (k * s) = E₀ ^ (2 * k * s) := by
        rw [← pow_succ', ← pow_add, show k * s - 1 + 1 + k * s = 2 * k * s by omega]
      have h4e : (4 : ℝ) ^ (k * s - 1) * (4 : ℝ) ^ (k * s) = (4 : ℝ) ^ (2 * k * s - 1) := by
        rw [← pow_add, show k * s - 1 + k * s = 2 * k * s - 1 by omega]
      field_simp
      rw [← hEe, ← h4e]; ring
    rw [hrew, div_le_iff₀ hden_pos] at hcomb
    have hme : (m : ℝ) ^ s * (m : ℝ) ^ (k * s - 1) = (m : ℝ) ^ (k * s + s - 1) := by
      rw [← pow_add, show s + (k * s - 1) = k * s + s - 1 by omega]
    have hpowE : E₀ ^ (2 * k * s) ≤ C₂ * (m : ℝ) ^ (k * s + s - 1) * (n : ℝ) ^ (k * s) := by
      calc E₀ ^ (2 * k * s)
          ≤ C₁ * (m : ℝ) ^ s * _ := hcomb
        _ = C₂ * ((m : ℝ) ^ s * (m : ℝ) ^ (k * s - 1)) * (n : ℝ) ^ (k * s) := by dsimp [C₂]; ring
        _ = _ := by rw [hme]
    let X : ℝ := C₂ ^ (1 / ((2 * k * s : ℕ) : ℝ)) *
      (m : ℝ) ^ ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / ((2 * k : ℕ) : ℝ)) * Real.sqrt n
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have h2ks_ne : ((2 * k * s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k * s ≠ 0)
    have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have hX_pow : X ^ (2 * k * s) = C₂ * (m : ℝ) ^ (k * s + s - 1) * (n : ℝ) ^ (k * s) := by
      dsimp [X]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (C₂ ^ _), ← Real.rpow_mul hC₂_nn,
        one_div_mul_cancel h2ks_ne, Real.rpow_one,
        ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hmR.le,
        show ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / ((2 * k : ℕ) : ℝ)) * ((2 * k * s : ℕ) : ℝ) =
          ((k * s + s - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ k * s + s), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          push_cast; field_simp; ring,
        Real.rpow_natCast, show 2 * k * s = 2 * (k * s) by ring, pow_mul, Real.sq_sqrt hnR.le]
    have hE_le : E₀ ≤ X := le_of_pow_le_pow_left₀ (by omega) hX_nn (hX_pow ▸ hpowE)
    calc E₀ ≤ X := hE_le
      _ ≤ C * _ := by
          dsimp [X]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hmain_nn
      _ ≤ C * _ := mul_le_mul_of_nonneg_left (by linarith) hC_nn

/-- **Theorem 2** (`thm:simple`): for `2 ≤ s ≤ t` and every even `L ≥ 2`,
`ex(m, n, K_{s, t}^{(L)}) ≤ C (m^{1/2 + (1 - 1/s)/L} √n + n)` for all `1 ≤ m ≤ n`. -/
theorem theorem_simple (s t L : ℕ) (hs : 2 ≤ s) (hst : s ≤ t)
    (hEven : Even L) (hL : 2 ≤ L) :
    ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (exBipartite m n (subdivision (completeBipartite s t) L) : ℝ) ≤
        C * ((m : ℝ) ^ ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / (L : ℝ)) * Real.sqrt n + n) := by
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  let Hhyp : Hypergraph (Fin s) (Fin t) s :=
    { inc := fun _ => Finset.univ
      uniform := fun _ => by simp }
  have hApex : Hhyp.HasApex := ⟨⟨0, by omega⟩, fun _ => Finset.mem_univ _⟩
  have hPart : Hhyp.IsPartite := ⟨id, fun _ c => ⟨c, ⟨Finset.mem_univ _, rfl⟩, fun _ h => h.2⟩⟩
  obtain ⟨C, hC⟩ := theorem_inc Hhyp L hs hEven hL hApex (Or.inr hPart)
  let emb : (subdivision (completeBipartite s t) L).Copy (subdivision (incidenceMultigraph Hhyp) L) :=
    { toHom :=
        { toFun
            | .inl (.inl i) => .inl (.inl i)
            | .inl (.inr j) => .inl (.inr j)
            | .inr ((i, j), r) => .inr (⟨(j, i), Finset.mem_univ _⟩, r)
          map_rel' := by
            rintro ((i₁ | j₁) | ⟨⟨i₁, j₁⟩, r₁⟩) ((i₂ | j₂) | ⟨⟨i₂, j₂⟩, r₂⟩) h
            · exact h
            · exact h
            · exact h
            · exact h
            · exact h
            · exact h
            · exact h
            · exact h
            · rcases h with ⟨hp, hr⟩; cases hp; exact ⟨rfl, hr⟩ }
      injective' := by
        rintro ((i₁ | j₁) | ⟨⟨i₁, j₁⟩, r₁⟩) ((i₂ | j₂) | ⟨⟨i₂, j₂⟩, r₂⟩) h <;> cases h <;> rfl }
  refine ⟨C, fun m n hm hmn => ?_⟩
  refine le_trans ?_ (hC m n hm hmn)
  let S₁ : Set ℕ := { r : ℕ | ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    IsBipAdj G ∧ IsEmpty ((subdivision (completeBipartite s t) L).Copy G) ∧ G.edgeSet.ncard = r }
  let S₂ : Set ℕ := { r : ℕ | ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    IsBipAdj G ∧ IsEmpty ((subdivision (incidenceMultigraph Hhyp) L).Copy G) ∧ G.edgeSet.ncard = r }
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨(Finset.univ : Finset (Sym2 (Fin m ⊕ Fin n))).card, ?_⟩
    rintro r ⟨G, _, _, rfl⟩
    rw [Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite _)]
    exact Finset.card_le_univ _
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨0, ⊥, fun _ _ h => h.elim, ⟨fun c => ?_⟩, by simp⟩
    have hadj : (subdivision (completeBipartite s t) L).Adj
        (.inl (.inl ⟨0, by omega⟩)) (.inr ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)) :=
      Or.inl ⟨rfl, rfl⟩
    exact (c.toHom.map_rel' hadj).elim
  exact_mod_cast csSup_le_csSup hS₂_bdd hS₁_ne fun r ⟨G, hbip, hno, hnc⟩ =>
    ⟨G, hbip, ⟨fun c => hno.elim (c.comp emb)⟩, hnc⟩

end EvenSubdiv
