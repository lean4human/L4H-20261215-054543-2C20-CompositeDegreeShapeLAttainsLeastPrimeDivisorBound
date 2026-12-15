import Mathlib

open SimpleGraph

/-- The two vertex orbits and the two unordered edge orbits of shape (L). -/
def BasicPotocnikShapeL {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ (f : G ≃g G) (v : V), f v ∈ U ↔ v ∈ U) ∧
  (∀ {u v : V}, (u ∈ U ↔ v ∈ U) → ∃ f : G ≃g G, f u = v) ∧
  (∀ {u v : V}, u ∉ U → v ∉ U → ¬ G.Adj u v) ∧
  (∃ u ∈ U, ∃ v ∈ U, G.Adj u v) ∧
  (∃ u ∈ U, ∃ w ∉ U, G.Adj u w) ∧
  (∀ {u v x y : V}, u ∈ U → v ∈ U → x ∈ U → y ∈ U →
    G.Adj u v → G.Adj x y → ∃ f : G ≃g G,
      (f u = x ∧ f v = y) ∨ (f u = y ∧ f v = x)) ∧
  (∀ {u w x z : V}, u ∈ U → w ∉ U → x ∈ U → z ∉ U →
    G.Adj u w → G.Adj x z → ∃ f : G ≃g G, f u = x ∧ f w = z)

def BasicPotocnikSeparates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) : Prop :=
  (Finset.univ \ C).card ≤ 1 ∨ ¬ (G.induce {v | v ∉ C}).Preconnected

noncomputable def BasicPotocnikVertexConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ C : Finset V, C.card = k ∧ BasicPotocnikSeparates G C}

/-- Bašić and Potočnik, arXiv:2612.18646v1, §6, p. 15, paragraph 2. -/
def wishpool_target_prop : Prop :=
  ∃ (n d : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (adj : DecidableRel G.Adj),
    letI := adj
    2 ≤ d ∧ ¬ Nat.Prime d ∧ G.Connected ∧ (∀ v, G.degree v = d) ∧
      BasicPotocnikShapeL G U ∧ BasicPotocnikVertexConnectivity G = Nat.minFac d
