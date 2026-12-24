import EvenSubdiv

/-!
# Verification checks and trusted-base audit for `EvenSubdiv`

Confirms by `rfl` the exact definitional unfolding of every core definition in `Defs.lean`,
pins the exact exported signatures of all main theorems, main lemmas, and key helpers, and
guards the `#print axioms` output of each exported declaration.
-/

section DefinitionalChecks

open EvenSubdiv

example {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) :
    IsBipAdj G = ∀ u v, G.Adj u v → u.isLeft ≠ v.isLeft := rfl

example (m n : ℕ) {W : Type} (H : SimpleGraph W) :
    exBipartite m n H =
      sSup { k : ℕ | ∃ G : SimpleGraph (Fin m ⊕ Fin n),
        IsBipAdj G ∧ IsEmpty (H.Copy G) ∧ G.edgeSet.ncard = k } := rfl

example {V E : Type} (F : Multigraph V E) (L : ℕ) (v : V) (e : E) (i : Fin (L - 1)) :
    (subdivision F L).Adj (.inl v) (.inr (e, i)) =
      ((v = F.src e ∧ i.val = 0) ∨ (v = F.dst e ∧ i.val + 2 = L)) := rfl

example {V E : Type} (F : Multigraph V E) (L : ℕ) (e₁ e₂ : E) (i j : Fin (L - 1)) :
    (subdivision F L).Adj (.inr (e₁, i)) (.inr (e₂, j)) =
      (e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := rfl

example {V E : Type} (F : Multigraph V E) (L : ℕ) (u v : V) :
    (subdivision F L).Adj (.inl u) (.inl v) = False := rfl

example {V E : Type} (F : Multigraph V E) (v : V) (e : E) :
    (subdivision F 2).Adj (.inl v) (.inr (e, ⟨0, Nat.zero_lt_one⟩)) =
      ((v = F.src e ∧ (0 : ℕ) = 0) ∨ (v = F.dst e ∧ (0 : ℕ) + 2 = 2)) := rfl

example (s t : ℕ) (p : Fin s × Fin t) :
    (completeBipartite s t).src p = .inl p.1 ∧
      (completeBipartite s t).dst p = .inr p.2 := ⟨rfl, rfl⟩

example {V E : Type} {s : ℕ} (H : Hypergraph V E s) :
    H.HasApex = ∃ a : V, ∀ e : E, a ∈ H.inc e := rfl

example {V E : Type} {s : ℕ} (H : Hypergraph V E s) :
    H.IsPartite = ∃ col : V → Fin s, ∀ e c, ∃! v, v ∈ H.inc e ∧ col v = c := rfl

example {V E : Type} {s : ℕ} (H : Hypergraph V E s)
    (p : { p : E × V // p.2 ∈ H.inc p.1 }) :
    (incidenceMultigraph H).src p = .inl p.1.2 ∧
      (incidenceMultigraph H).dst p = .inr p.1.1 := ⟨rfl, rfl⟩

example (H : Host) (T : BipTree) (φ : T.V → H.V) :
    treeWeight H T φ = ∏ u : T.V, H.rho (φ u) ^ ((T.graph.degree u : ℤ) - 1) := rfl

example (H : Host) (T : BipTree) (F : Finset (T.V → H.V)) :
    famWeight H T F = ∑ φ ∈ F, treeWeight H T φ := rfl

example (H : Host) (T : BipTree) :
    treeNorm H T =
      H.edgeCount * H.a ^ ((T.countSide true : ℤ) - 1) * H.b ^ ((T.countSide false : ℤ) - 1) := rfl

example (η h : ℕ) : threshold η h = (η : ℝ) ^ (h ^ 2) := rfl

example (H : Host) (T : BipTree) (η : ℕ) (F : Finset (T.V → H.V)) (y : T.Leaf → H.V) :
    IsHeavy H T η F y = (threshold η T.edges ≤ famWeight H T (T.leafClass F y)) := rfl

example (H : Host) (T : BipTree) (η : ℕ) (F : Finset (T.V → H.V)) (y : T.Leaf → H.V) :
    IsLight H T η F y = (famWeight H T (T.leafClass F y) < threshold η T.edges) := rfl

example {V : Type} (G : SimpleGraph V) (L : ℕ) (u v : V) (p : Fin (L + 1) → V) :
    IsSimplePath G L u v p =
      (Function.Injective p ∧ p 0 = u ∧ p (Fin.last L) = v ∧
        ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ)) := rfl

example {V : Type} (G : SimpleGraph V) (L h : ℕ) (u v : V) :
    IsLinked G L h u v =
      (u ≠ v ∧ ∃ P : Fin h → Fin (L + 1) → V,
        (∀ r, IsSimplePath G L u v (P r)) ∧
        ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j : Fin (L + 1),
          0 < i.val → i.val < L → 0 < j.val → j.val < L → P r₁ i ≠ P r₂ j) := rfl

end DefinitionalChecks

section SignatureChecks

open EvenSubdiv

-- Theorem 1
example : ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    (F : Multigraph V E) (L : ℕ), Even L → 2 ≤ L →
    ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (exBipartite m n (subdivision F L) : ℝ) ≤
        C * ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (L : ℝ)) * Real.sqrt n + n) :=
  @theorem_multi

-- Theorem 2
example : ∀ (s t L : ℕ), 2 ≤ s → s ≤ t → Even L → 2 ≤ L →
    ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (exBipartite m n (subdivision (completeBipartite s t) L) : ℝ) ≤
        C * ((m : ℝ) ^ ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / (L : ℝ)) * Real.sqrt n + n) :=
  @theorem_simple

-- Theorem 3
example : ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    {s : ℕ} (Hhyp : Hypergraph V E s) (L : ℕ),
    2 ≤ s → Even L → 2 ≤ L → Hhyp.HasApex → (L = 2 ∨ Hhyp.IsPartite) →
    ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (exBipartite m n (subdivision (incidenceMultigraph Hhyp) L) : ℝ) ≤
        C * ((m : ℝ) ^ ((1 : ℝ) / 2 + (1 - 1 / (s : ℝ)) / (L : ℝ)) * Real.sqrt n + n) :=
  @theorem_inc

-- Main lemma 1: robustness
example : ∀ (H : Host) (T : BipTree) {η : ℕ},
    2 ≤ T.edges → 2 * T.edges ^ 2 ≤ η →
    ∀ {F₀ : Finset (T.V → H.V)}, IsAdmissible H T η F₀ →
    (∀ φ ∈ F₀, IsHeavy H T η F₀ (T.leafVec φ)) →
    ∃ F' ⊆ F₀, IsRobust H T η F' ∧
      famWeight H T (F₀ \ F') ≤ 2 * (T.numExtPairs : ℝ) * (η : ℝ) * treeNorm H T / H.b :=
  @lem_robust

-- Main lemma 2: path stretching
example : ∀ {H : Host} {k j l h η : ℕ} {s₀ : Bool}
    {F : Finset (Fin (j + 1) → H.V)}, IsRobust H (pathTree j s₀) η F →
    2 ≤ j → j ≤ 2 * k → 1 ≤ l → j ≤ k + l → 2 * l ≤ j →
    ∀ {φ : Fin (j + 1) → H.V}, φ ∈ F →
    ∀ {a : ℕ} (ha : a + 2 * l ≤ j), h * (2 * k) + 2 * k + 1 ≤ η →
    IsLinked H.graph (2 * k) h (φ ⟨a, by omega⟩) (φ ⟨a + 2 * l, by omega⟩) :=
  @lem_stretch

-- Main lemma 3: diffusion
example : ∀ (H : Host) (R : SimpleGraph H.V) [DecidableRel R.Adj]
    {u v j : ℕ}, 1 ≤ u → 1 ≤ v → 2 ≤ j → ∀ (s₀ : Bool),
    (∀ A B : Finset H.V, A.card = u → B.card = v → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ R.Adj x y) →
    (famWeight H (pathTree j s₀)
        ((sideHomFinset H (pathTree j s₀)).filter fun φ => R.Adj (φ 0) (φ (Fin.last j))) /
      treeNorm H (pathTree j s₀)) ^ (u * v) ≤
      ((u + v).choose 2 : ℝ) / H.b :=
  @lem_diffuse

-- Main lemma 4: target spiders
example : ∀ (H : Host) {s k h η : ℕ}, 2 ≤ s → ∀ (hk : 1 ≤ k)
    {ℓ d : Fin s → ℕ}, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ 2 * k) →
    (∀ i j, i ≠ j → 2 * k < ℓ i + ℓ j) →
    (∀ i, Even (d i)) → (∀ i, 2 * ℓ i ≤ 2 * k + d i) →
    ∀ (hd_hi : ∀ i, d i ≤ ℓ i)
    {F' : Finset ((spiderTree s ℓ false).V → H.V)},
    IsRobust H (spiderTree s ℓ false) η F' →
    ∀ {φ : (spiderTree s ℓ false).V → H.V}, φ ∈ F' →
    h * (1 + s * (2 * k)) + 1 ≤ η →
    ∃ sp : Fin h → (spiderTree s (fun _ => 2 * k) false).V → H.V,
      (∀ r, IsCopy H (spiderTree s (fun _ => 2 * k) false) (sp r)) ∧
      (∀ r (i : Fin s), sp r (.inr ⟨i, ⟨2 * k - 1, by dsimp only; omega⟩⟩) =
        φ (spiderPt ℓ i (d i) (hd_hi i))) ∧
      ∀ r₁ r₂, r₁ ≠ r₂ → ∀ u₁ u₂,
        ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u₁ →
        ¬ (spiderTree s (fun _ => 2 * k) false).IsLeaf u₂ →
        sp r₁ u₁ ≠ sp r₂ u₂ :=
  @lem_targets

-- Key helpers
example : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
    ∀ (G₀ : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G₀.Adj],
    IsBipAdj G₀ → 0 < G₀.edgeFinset.card →
    ∃ H : Host,
      Nonempty (H.graph.Copy G₀) ∧
      H.a = (G₀.edgeFinset.card : ℝ) / (4 * m) ∧
      H.b = (G₀.edgeFinset.card : ℝ) / (4 * n) ∧
      (G₀.edgeFinset.card : ℝ) / 2 < H.edgeCount ∧
      H.b ≤ (m : ℝ) / 4 ∧
      (Finset.univ.filter fun v : H.V => H.side v = false).card ≤ m ∧
      (Finset.univ.filter fun v : H.V => H.side v = true).card ≤ n :=
  @prune_bipartite

example : ∀ (H : Host) (T : BipTree),
    famWeight H T (sideHomFinset H T) = treeNorm H T :=
  @sum_treeWeight_eq_treeNorm

example : ∀ (p : ℕ), 1 ≤ p →
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.CliqueFree (p + 1) → p * (2 * G.edgeFinset.card) ≤ (p - 1) * (Fintype.card α) ^ 2 :=
  @turan_edges_nat

example : ∀ (s c r : ℕ), 1 ≤ c →
    ∃ Q : ℕ, ∀ (col : Finset (Fin Q) → Fin c),
      ∃ S : Finset (Fin Q), S.card = r ∧ ∃ a : Fin c,
        ∀ e ⊆ S, e.card = s → col e = a :=
  @hypergraph_ramsey

example : ∀ {V E : Type} [Fintype V] [Fintype E]
    (F : Multigraph V E) {k h : ℕ}, 1 ≤ k →
    Fintype.card V + Fintype.card E * (2 * k - 1) ≤ h →
    ∀ {W : Type} (G : SimpleGraph W) (f : V → W), Function.Injective f →
    (∀ e : E, IsLinked G (2 * k) h (f (F.src e)) (f (F.dst e))) →
    Nonempty ((subdivision F (2 * k)).Copy G) :=
  @exists_subdivision_copy_of_linked

end SignatureChecks

section AxiomChecks

/--
info: 'EvenSubdiv.theorem_multi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.theorem_multi

/--
info: 'EvenSubdiv.theorem_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.theorem_simple

/--
info: 'EvenSubdiv.theorem_inc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.theorem_inc

/--
info: 'EvenSubdiv.lem_robust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.lem_robust

/--
info: 'EvenSubdiv.lem_stretch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.lem_stretch

/--
info: 'EvenSubdiv.lem_diffuse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.lem_diffuse

/--
info: 'EvenSubdiv.lem_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.lem_targets

/--
info: 'EvenSubdiv.prune_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.prune_bipartite

/--
info: 'EvenSubdiv.sum_treeWeight_eq_treeNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.sum_treeWeight_eq_treeNorm

/--
info: 'EvenSubdiv.turan_edges_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.turan_edges_nat

/--
info: 'EvenSubdiv.hypergraph_ramsey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.hypergraph_ramsey

/--
info: 'EvenSubdiv.exists_subdivision_copy_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EvenSubdiv.exists_subdivision_copy_of_linked

end AxiomChecks
