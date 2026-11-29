import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1
import Mathlib.Tactic

open EuclideanGeometry
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1.H3 := by
  intro S _ A hA
  have bridge : ∀ (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²),
      ((↑L ∩ ↑S : Set ℝ²)).ncard = (S.filter (fun p => p ∈ L)).card := by
    intro S L
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [Finset.coe_filter]
    tauto
  have hcard : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hmem := hA L hL
    simp only [linesWithPointsFor] at hmem
    have h4 : ((↑L ∩ ↑S : Set ℝ²)).ncard = 4 := hmem.2
    rw [bridge S L] at h4
    exact h4
  rw [Finset.sum_congr rfl hcard]
  simp [Finset.sum_const]
  ring
