import Falconer.RenLocalParentIncidenceRefine

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y Q U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq U]

/-- Weighted averaging on the exact selected coarse edge graph.
The chosen parent sees a large total mass of original point cells,
not merely a large number of representatives. -/
theorem ren_coarse_parent_weighted_average
    (Pc : Finset Q) (Tc : Finset U) (Fc : Q → Finset U) (Dc : ℕ)
    (hPc : Pc.Nonempty) (hDc : 0<Dc)
    (hFc : ∀ Q₀∈Pc, Fc Q₀⊆Tc ∧ (Fc Q₀).card=Dc)
    (w : Q → ℝ) (hw : ∀ Q₀∈Pc, 0≤w Q₀) :
    ∃ u∈Tc, (Dc:ℝ)*(∑ Q₀∈Pc,w Q₀)≤
      Tc.card*(∑ Q₀∈Pc.filter (fun Q₀=>u∈Fc Q₀),w Q₀) := by
  have hT : Tc.Nonempty := by
    obtain ⟨Q₀,hQ⟩ := hPc
    have hf : (Fc Q₀).Nonempty := Finset.card_pos.mp (by rw [(hFc Q₀ hQ).2]; exact hDc)
    exact hf.mono (hFc Q₀ hQ).1
  let f := fun u : U => ∑ Q₀∈Pc.filter (fun Q₀=>u∈Fc Q₀),w Q₀
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image Tc f hT
  refine ⟨u,hu,?_⟩
  have heq : ∑ v∈Tc,f v=(Dc:ℝ)*(∑ Q₀∈Pc,w Q₀) := by
    dsimp [f]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hh (Q₀ : Q) (hQ : Q₀∈Pc) : (∑ v∈Tc, if v∈Fc Q₀ then w Q₀ else 0)=(Dc:ℝ)*w Q₀ := by
      rw [←Finset.sum_filter]
      have he : Tc.filter (fun v=>v∈Fc Q₀)=Fc Q₀ := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun hv=>⟨(hFc Q₀ hQ).1 hv,hv⟩⟩
      rw [he,Finset.sum_const,nsmul_eq_mul,(hFc Q₀ hQ).2]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hh
  rw [←heq]
  calc
    _ ≤ ∑ _v∈Tc,f u := Finset.sum_le_sum hmax
    _ = _ := by simp [f]

/-- Actual parent selected by coarse weighted averaging has many
original fine edges; it also has the true globally charged parent
capacity, from the original same-selection refinement. -/
theorem ren_special_parent_original_edges
    (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (π : X → Q) (τ : Y → U)
    (Pc : Finset Q) (Tc : Finset U) (Fc : Q → Finset U) (Dc D : ℕ)
    (hPc : Pc.Nonempty) (hDc : 0<Dc) (hD : 0<D)
    (hFc : ∀ Q₀∈Pc, Fc Q₀⊆Tc ∧ (Fc Q₀).card=Dc)
    (H : ℝ) (hH : 0≤H)
    (hmass : ∀ Q₀∈Pc,∀ u∈Fc Q₀,
      (D:ℝ)*(P.filter fun p=>π p=Q₀).card≤H*Dc*
        (renParentFibre (renParentEdges (P.filter fun p=>π p=Q₀) T F)
          (fun z=>τ z.2) u).card)
    (hcap : ∀ u∈Tc, (renParentFibre T τ u).card*Tc.card≤2*T.card) :
    ∃ u∈Tc, (renParentFibre T τ u).card*Tc.card≤2*T.card ∧
      (D:ℝ)*(∑ Q₀∈Pc,((P.filter fun p=>π p=Q₀).card:ℝ))≤
        H*Tc.card*(∑ Q₀∈Pc.filter (fun Q₀=>u∈Fc Q₀),
          ((renParentFibre (renParentEdges (P.filter fun p=>π p=Q₀) T F)
            (fun z=>τ z.2) u).card:ℝ)) := by
  let w := fun Q₀ => ((P.filter fun p=>π p=Q₀).card:ℝ)
  obtain ⟨u,hu,havg⟩ := ren_coarse_parent_weighted_average Pc Tc Fc Dc hPc hDc hFc w (by intro Q₀ hQ; dsimp [w]; positivity)
  refine ⟨u,hu,hcap u hu,?_⟩
  let G := Pc.filter (fun Q₀=>u∈Fc Q₀)
  let f := fun Q₀ => ((renParentFibre (renParentEdges (P.filter fun p=>π p=Q₀) T F)
    (fun z=>τ z.2) u).card:ℝ)
  have hb : (D:ℝ)*(∑ Q₀∈G,w Q₀)≤H*Dc*(∑ Q₀∈G,f Q₀) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun Q₀ hQ => hmass Q₀ (Finset.mem_filter.mp hQ).1 u (Finset.mem_filter.mp hQ).2
  have hDc0 : 0<(Dc:ℝ) := by exact_mod_cast hDc
  apply le_of_mul_le_mul_right _ hDc0
  change (D:ℝ)*(∑ Q₀∈Pc,w Q₀)*Dc≤H*Tc.card*(∑ Q₀∈G,f Q₀)*Dc
  calc
    _ = (D:ℝ)*(Dc*(∑ Q₀∈Pc,w Q₀)) := by ring
    _ ≤ D*(Tc.card*(∑ Q₀∈G,w Q₀)) := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
    _ = Tc.card*(D*(∑ Q₀∈G,w Q₀)) := by ring
    _ ≤ Tc.card*(H*Dc*(∑ Q₀∈G,f Q₀)) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = _ := by ring

end
end Falconer
