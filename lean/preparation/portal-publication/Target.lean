import Mathlib

/- The graph and spanning-copy definitions follow Trureturing's SixLeafWitness
   (Apache-2.0). -/

open SimpleGraph

abbrev Problem91BalancedDoubleStarColoring (a : Nat) := TopEdgeLabeling (Fin (2 * a + 2)) (Fin 3)

abbrev Problem91BalancedDoubleStarVertices (a : Nat) := Bool ⊕ (Fin a ⊕ Fin a)

/-- The central edge and the two disjoint sets of pendant edges. -/
def problem91BalancedDoubleStar (a : Nat) : SimpleGraph (Problem91BalancedDoubleStarVertices a) where
  Adj u v :=
    match u, v with
    | .inl b, .inl d => b ≠ d
    | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
    | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
    | .inr _, .inr _ => False
  symm := ⟨by
    intro u v
    rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
    all_goals first | exact Ne.symm | exact id⟩
  loopless := ⟨by rintro (b | (i | i)) <;> simp⟩

/-- A spanning copy whose tree edges omit one of the three available colours. -/
def Problem91HasSpanningDoubleStarCopy {a : Nat} (χ : Problem91BalancedDoubleStarColoring a) : Prop :=
  ∃ (c : Fin 3) (f : Problem91BalancedDoubleStarVertices a ≃ Fin (2 * a + 2)),
    (problem91BalancedDoubleStar a).map f.toEmbedding ≤ (χ.labelGraph c)ᶜ

def problem91AvoidingLeafCounts : Set Nat :=
  {a | 1 ≤ a ∧ ∃ χ : Problem91BalancedDoubleStarColoring a, ¬ Problem91HasSpanningDoubleStarCopy χ}

/-- Khamseh and Safareh, Problem 9.1, first sentence. -/
def wishpool_target_prop : Prop :=
  IsLeast problem91AvoidingLeafCounts 6
