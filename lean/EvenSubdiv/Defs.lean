import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# Core definitions for asymmetric extremal numbers of even subdivisions

Defines the bipartite extremal number, multigraph subdivisions, hypergraph
incidence multigraphs, pruned host graphs, weighted labelled bipartite trees,
admissible and robust families, and linked vertex pairs.
-/

namespace EvenSubdiv

/-! ## Bipartite extremal numbers and forbidden patterns -/

/-- A simple graph on `Fin m ⊕ Fin n` whose edges cross between the two parts. -/
def IsBipAdj {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) : Prop :=
  ∀ u v, G.Adj u v → u.isLeft ≠ v.isLeft

/-- Maximum number of edges in a simple bipartite graph with parts of sizes
`m` and `n` containing no copy (injective graph homomorphism) of `H`. -/
noncomputable def exBipartite (m n : ℕ) {W : Type} (H : SimpleGraph W) : ℕ :=
  sSup { k : ℕ | ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    IsBipAdj G ∧ IsEmpty (H.Copy G) ∧ G.edgeSet.ncard = k }

/-- A loopless multigraph with vertex type `V` and edge type `E`. -/
structure Multigraph (V E : Type) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

/-- The `L`-subdivision `F^{(L)}` of a loopless multigraph `F` (for `2 ≤ L`),
replacing each edge `e` by an `L`-edge path through `L - 1` fresh vertices. -/
def subdivision {V E : Type} (F : Multigraph V E) (L : ℕ) :
    SimpleGraph (V ⊕ (E × Fin (L - 1))) where
  Adj x y :=
    match x, y with
    | .inl v, .inr (e, i) | .inr (e, i), .inl v =>
        (v = F.src e ∧ i.val = 0) ∨ (v = F.dst e ∧ i.val + 2 = L)
    | .inr (e₁, i), .inr (e₂, j) =>
        e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .inl _, .inl _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl _ => exact h
    | inr p => rcases h with ⟨_, h | h⟩ <;> omega⟩

/-- The complete bipartite graph `K_{s,t}` viewed as a loopless multigraph. -/
def completeBipartite (s t : ℕ) : Multigraph (Fin s ⊕ Fin t) (Fin s × Fin t) where
  src p := .inl p.1
  dst p := .inr p.2
  loopless _ := Sum.inl_ne_inr

/-- An `s`-uniform hypergraph with possible repeated edges indexed by `E`. -/
structure Hypergraph (V E : Type) (s : ℕ) where
  inc : E → Finset V
  uniform : ∀ e, (inc e).card = s

/-- A vertex belonging to every edge of `H`. -/
def Hypergraph.HasApex {V E : Type} {s : ℕ} (H : Hypergraph V E s) : Prop :=
  ∃ a : V, ∀ e : E, a ∈ H.inc e

/-- A partition of the vertices of `H` into `s` classes, each meeting every edge once. -/
def Hypergraph.IsPartite {V E : Type} {s : ℕ} (H : Hypergraph V E s) : Prop :=
  ∃ col : V → Fin s, ∀ e c, ∃! v, v ∈ H.inc e ∧ col v = c

/-- The bipartite incidence graph `Inc(H)` of a hypergraph `H` as a multigraph. -/
def incidenceMultigraph {V E : Type} {s : ℕ} (H : Hypergraph V E s) :
    Multigraph (V ⊕ E) { p : E × V // p.2 ∈ H.inc p.1 } where
  src p := .inl p.1.2
  dst p := .inr p.1.1
  loopless _ := Sum.inl_ne_inr

/-! ## Pruned bipartite host graphs -/

/-- A nonempty finite bipartite graph with minimum degree thresholds `a ≥ b > 0`
on its two parts (`false` = `M`-side, `true` = `N`-side). -/
structure Host where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  graph : SimpleGraph V
  [decAdj : DecidableRel graph.Adj]
  side : V → Bool
  bip : ∀ u v, graph.Adj u v → side u ≠ side v
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  hba : b ≤ a
  minDegLeft : ∀ v, side v = false → a ≤ graph.degree v
  minDegRight : ∀ v, side v = true → b ≤ graph.degree v
  nonemptyEdges : 0 < graph.edgeFinset.card

attribute [instance] Host.fintypeV Host.decEqV Host.decAdj

namespace Host
def degR (H : Host) (v : H.V) : ℝ := (H.graph.degree v : ℝ)
def sideMin (H : Host) (s : Bool) : ℝ := if s then H.b else H.a
noncomputable def rho (H : Host) (v : H.V) : ℝ := H.sideMin (H.side v) / H.degR v
def edgeCount (H : Host) : ℝ := (H.graph.edgeFinset.card : ℝ)
end Host

/-! ## Labelled bipartite trees and subtree weights -/

/-- A finite labelled tree equipped with a compatible 2-coloring `side`. -/
structure BipTree where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  graph : SimpleGraph V
  [decAdj : DecidableRel graph.Adj]
  isTree : graph.IsTree
  side : V → Bool
  bip : ∀ u v, graph.Adj u v → side u ≠ side v

attribute [instance] BipTree.fintypeV BipTree.decEqV BipTree.decAdj

namespace BipTree

/-- Number of edges `|V(T)| - 1` of a tree. -/
def edges (T : BipTree) : ℕ := Fintype.card T.V - 1

/-- Number of vertices assigned to side `s`. -/
def countSide (T : BipTree) (s : Bool) : ℕ :=
  (Finset.univ.filter fun u : T.V => T.side u = s).card

/-- Leaf (`deg u = 1`) and nonleaf (`1 < deg u`) predicates. -/
def IsLeaf (T : BipTree) (u : T.V) : Prop := T.graph.degree u = 1
def IsNonleaf (T : BipTree) (u : T.V) : Prop := 1 < T.graph.degree u

instance (T : BipTree) (u : T.V) : Decidable (T.IsLeaf u) :=
  inferInstanceAs (Decidable (T.graph.degree u = 1))
instance (T : BipTree) (u : T.V) : Decidable (T.IsNonleaf u) :=
  inferInstanceAs (Decidable (1 < T.graph.degree u))

/-- The subtype of leaves of `T`. -/
abbrev Leaf (T : BipTree) : Type := { u : T.V // T.IsLeaf u }

/-- A vertex subset forming a nonempty connected induced subtree of `T`. -/
def IsSubtree (T : BipTree) (S : Finset T.V) : Prop :=
  (T.graph.induce (S : Set T.V)).Connected

/-- Induced bipartite tree on a connected subset `S`. -/
abbrev sub (T : BipTree) (S : Finset T.V) (hS : T.IsSubtree S) : BipTree where
  V := S
  graph := T.graph.induce (S : Set T.V)
  decAdj x y := T.decAdj x.1 y.1
  isTree := ⟨hS, T.isTree.isAcyclic.induce _⟩
  side x := T.side x.1
  bip _ _ h := T.bip _ _ h

/-- Vertices of the component of `w` in `T - u`, together with `u`. -/
noncomputable def branch (T : BipTree) (u w : T.V) : Finset T.V := by
  classical
  exact Set.toFinset { v : T.V | v = u ∨ ∃ (hv : v ≠ u) (hw : w ≠ u),
    (T.graph.induce ({u}ᶜ : Set T.V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ }

lemma mem_branch (T : BipTree) {u w v : T.V} :
    v ∈ T.branch u w ↔ v = u ∨ ∃ (hv : v ≠ u) (hw : w ≠ u),
      (T.graph.induce ({u}ᶜ : Set T.V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  classical simp [branch]

lemma isSubtree_branch (T : BipTree) {u w : T.V} (huw : T.graph.Adj u w) :
    T.IsSubtree (T.branch u w) := by
  let G' := T.graph.induce (T.branch u w : Set T.V)
  have huS : u ∈ T.branch u w := T.mem_branch.2 (Or.inl rfl)
  have lift : ∀ {a b : ({u}ᶜ : Set T.V)},
      (T.graph.induce ({u}ᶜ : Set T.V)).Walk a b → b.1 = w →
      ∃ ha : a.1 ∈ T.branch u w, G'.Reachable ⟨a.1, ha⟩ ⟨u, huS⟩ := by
    intro a b q hb
    induction q with
    | @nil c =>
        rcases c with ⟨cv, hcv⟩; dsimp at hb; subst hb
        exact ⟨T.mem_branch.2 (Or.inr ⟨hcv, hcv, .refl _⟩),
          SimpleGraph.Adj.reachable (G := G') huw.symm⟩
    | @cons x y z hxy q ih =>
        obtain ⟨hyS, hyu⟩ := ih hb
        have hwu : w ≠ u := hb ▸ z.2
        have hxS : x.1 ∈ T.branch u w := T.mem_branch.2 (Or.inr ⟨x.2, hwu, by
          have hz : z = ⟨w, hwu⟩ := Subtype.ext hb; exact ⟨hz ▸ .cons hxy q⟩⟩)
        have he : G'.Adj ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ := hxy
        exact ⟨hxS, he.reachable.trans hyu⟩
  have reach_u : ∀ x : T.branch u w, G'.Reachable x ⟨u, huS⟩ := by
    rintro ⟨v, hv⟩
    rcases T.mem_branch.1 hv with rfl | ⟨_, _, ⟨p⟩⟩
    · exact .refl _
    · exact (lift p rfl).2
  have : Nonempty (T.branch u w) := ⟨⟨u, huS⟩⟩
  exact ⟨fun x y => (reach_u x).trans (reach_u y).symm⟩

/-- The subtree of `T` consisting of the `w`-component of `T - u` with `u` restored. -/
noncomputable abbrev branchSub (T : BipTree) (u w : T.V) (huw : T.graph.Adj u w) : BipTree :=
  T.sub (T.branch u w) (T.isSubtree_branch huw)

/-- Restriction of a vertex map to a leaf tuple, and its leaf class inside `F`. -/
def leafVec (T : BipTree) {α : Type} (φ : T.V → α) : T.Leaf → α := fun u => φ u.1
def leafClass (T : BipTree) {α : Type} [DecidableEq α]
    (F : Finset (T.V → α)) (y : T.Leaf → α) : Finset (T.V → α) :=
  F.filter fun φ => T.leafVec φ = y

/-- A pair `(S, S')` of nonempty connected subtrees with `S ⊂ S'` and `|S'| = |S| + 1`. -/
def IsExtPair (T : BipTree) (p : Finset T.V × Finset T.V) : Prop :=
  T.IsSubtree p.1 ∧ T.IsSubtree p.2 ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1

/-- Number `c_T` of one-vertex subtree extension pairs in `T`. -/
noncomputable def numExtPairs (T : BipTree) : ℕ := by
  classical exact (Finset.univ.filter T.IsExtPair).card

end BipTree

/-- Restrict a map or a family of maps (counting distinct restrictions once) to `S`. -/
def restrictMap {U α : Type} (S : Finset U) (φ : U → α) : S → α := fun x => φ x.1
def restrictFam {U α : Type} [Fintype U] [DecidableEq U] [DecidableEq α]
    (S : Finset U) (F : Finset (U → α)) : Finset (S → α) := F.image (restrictMap S)

/-- A graph homomorphism `T → H` preserving sides, and a copy (injective side homomorphism). -/
def IsSideHom (H : Host) (T : BipTree) (φ : T.V → H.V) : Prop :=
  (∀ u, H.side (φ u) = T.side u) ∧ ∀ u v, T.graph.Adj u v → H.graph.Adj (φ u) (φ v)
def IsCopy (H : Host) (T : BipTree) (φ : T.V → H.V) : Prop :=
  IsSideHom H T φ ∧ Function.Injective φ

/-- Weights `w_T(φ) = ∏_u ρ(φ u)^{deg u - 1}`, `w_T(F)`, and `Z_T = E a^{|T_N|-1} b^{|T_M|-1}`. -/
noncomputable def treeWeight (H : Host) (T : BipTree) (φ : T.V → H.V) : ℝ :=
  ∏ u : T.V, H.rho (φ u) ^ ((T.graph.degree u : ℤ) - 1)
noncomputable def famWeight (H : Host) (T : BipTree) (F : Finset (T.V → H.V)) : ℝ :=
  ∑ φ ∈ F, treeWeight H T φ
noncomputable def treeNorm (H : Host) (T : BipTree) : ℝ :=
  H.edgeCount * H.a ^ ((T.countSide true : ℤ) - 1) * H.b ^ ((T.countSide false : ℤ) - 1)

/-! ## Heavy/light classes, admissibility, robustness, and linkage -/

/-- Heaviness threshold `H_h = η^{h^2}`, and heavy/light leaf-class predicates. -/
def threshold (η h : ℕ) : ℝ := (η : ℝ) ^ (h ^ 2)
def IsHeavy (H : Host) (T : BipTree) (η : ℕ) (F : Finset (T.V → H.V)) (y : T.Leaf → H.V) : Prop :=
  threshold η T.edges ≤ famWeight H T (T.leafClass F y)
def IsLight (H : Host) (T : BipTree) (η : ℕ) (F : Finset (T.V → H.V)) (y : T.Leaf → H.V) : Prop :=
  famWeight H T (T.leafClass F y) < threshold η T.edges

/-- A family of copies is admissible if splitting at any nonleaf yields only light classes
in the restriction to each branch. -/
def IsAdmissible (H : Host) (T : BipTree) (η : ℕ) (F : Finset (T.V → H.V)) : Prop :=
  (∀ φ ∈ F, IsCopy H T φ) ∧
    ∀ u, T.IsNonleaf u → ∀ w (hw : T.graph.Adj u w), ∀ φ ∈ F,
      IsLight H (T.branchSub u w hw) η (restrictFam (T.branch u w) F)
        ((T.branchSub u w hw).leafVec (restrictMap (T.branch u w) φ))

/-- A family of copies is `η`-robust if every occurring leaf vector appears on `η` copies
pairwise disjoint off the leaves, and every occurring restriction to `S` extends in at least
`η` distinct ways to any one-vertex connected enlargement `S'`. -/
def IsRobust (H : Host) (T : BipTree) (η : ℕ) (F : Finset (T.V → H.V)) : Prop :=
  (∀ φ ∈ F, IsCopy H T φ) ∧
  (∀ φ ∈ F, ∃ C : Finset (T.V → H.V), C ⊆ T.leafClass F (T.leafVec φ) ∧ C.card = η ∧
    (C : Set (T.V → H.V)).Pairwise fun ψ₁ ψ₂ =>
      ∀ u₁ u₂, ¬ T.IsLeaf u₁ → ¬ T.IsLeaf u₂ → ψ₁ u₁ ≠ ψ₂ u₂) ∧
  (∀ S S' : Finset T.V, T.IsExtPair (S, S') → ∀ φ ∈ F,
    η ≤ (restrictFam S' (F.filter fun ψ => restrictMap S ψ = restrictMap S φ)).card)

/-- A simple `L`-edge path from `u` to `v` in `G`, and `(L, h)`-linked distinct vertices. -/
def IsSimplePath {V : Type} (G : SimpleGraph V) (L : ℕ) (u v : V)
    (p : Fin (L + 1) → V) : Prop :=
  Function.Injective p ∧ p 0 = u ∧ p (Fin.last L) = v ∧
    ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ)

def IsLinked {V : Type} (G : SimpleGraph V) (L h : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ ∃ P : Fin h → Fin (L + 1) → V,
    (∀ r, IsSimplePath G L u v (P r)) ∧
    ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i j : Fin (L + 1),
      0 < i.val → i.val < L → 0 < j.val → j.val < L → P r₁ i ≠ P r₂ j

end EvenSubdiv
