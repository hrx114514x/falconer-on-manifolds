import Falconer.RenProjectionPairTrim
import Falconer.RenProjectedWedgePlateCount
import Falconer.RenPointPlaneProfile
import Falconer.RenTwoEnergyGoodAxes

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ} {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Finite original-label version of Ren Proposition 4.3. Every good
original tube axis has robust ball and positive rank-k plate
nonconcentration for all large original point subsets simultaneously.
The rank-k estimate is stated in powered form, exactly equivalent
to the positive exponent β/(2(k+2)). -/
theorem ren_good_projected_axes
    (x : X → E) (G : Finset Y) (u : Y → E) (hX : Nonempty X) (hG : G.Nonempty)
    (N k : ℕ) (hk : k+1 ≤ d)
    (q t β Kp Kq Kβ R : ℝ)
    (hq : 0 ≤ q) (hqt : q ≤ t) (hβ : 0<β) (hβt : β ≤ t-(k:ℝ))
    (hKp : 1 ≤ Kp) (hKq : 1 ≤ Kq) (hKβ : 1 ≤ Kβ) (hR : 1 ≤ R)
    (hx : ∀ p,‖x p‖ ≤ R/2)
    (hball : ∀ c:E,∀ r ≥ renDepthRadius N,
      ((Finset.univ.filter fun p : X=>‖x p-c‖ ≤ r).card:ℝ) ≤ Kp*(Fintype.card X)*r^t)
    (hu : ∀ g∈G,‖u g‖=1)
    (hline : ∀ W:Submodule ℝ E,Module.finrank ℝ W=1  → ∀ r ≥ renDepthRadius N,
      ((G.filter fun g=>‖Wᗮ.orthogonalProjection (u g)‖ ≤ r).card:ℝ) ≤ Kq*G.card*r^q)
    (hband : ∀ W:Submodule ℝ E,Module.finrank ℝ W=k+1  → ∀ r ≥ renDepthRadius N,
      ((G.filter fun g=>‖Wᗮ.orthogonalProjection (u g)‖ ≤ r).card:ℝ) ≤ Kβ*G.card*r^β) :
    let δ := renDepthRadius N
    let Cq := (1+(N+1:ℕ)*2^q)^2*Kp*Kq
    let Cp := (2*R+1)^k*2^t*Kp
    let Cβ := (1+(N+1:ℕ)*2^β)^(k+2)*Cp^(k+1)*Kβ
    let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
    ∃ S : Finset Y,S⊆G ∧ (G.card:ℝ) ≤ 2*S.card ∧
      ∀ g∈S,∀ a>0,∀ P' : Finset X,P'.Nonempty  → a*(Fintype.card X) ≤ (P'.card:ℝ)  →
        ∃ P'' : Finset X,P''⊆P' ∧ (P'.card:ℝ) ≤ 2*P''.card ∧
          (∀ c : E,∀ r ≥ δ,((P''.filter fun p=>‖renPerpendicular (u g) (x p)-c‖ ≤ r).card:ℝ) ≤
             (16*Cq/a^2)*P''.card*(2*r)^q) ∧
          (∀ c : E,∀ W : Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r,δ ≤ r  → r ≤ 1  →
            ((P''.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular (u g) (x p)-c)‖ ≤ r).card:ℝ)^(k+2) ≤
              (4*Cβ*(2/a)^(k+2))*H^β*(P''.card:ℝ)^(k+2)*r^(β/2)) := by
  dsimp only
  let δ := renDepthRadius N
  let Cq : ℝ := (1+(N+1:ℕ)*(2:ℝ)^q)^2*Kp*Kq
  let Cp : ℝ := (2*R+1)^k*(2:ℝ)^t*Kp
  let Cβ : ℝ := (1+(N+1:ℕ)*(2:ℝ)^β)^(k+2)*Cp^(k+1)*Kβ
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let P : Finset X := Finset.univ
  have hδ := renDepthRadius_pos N
  have ht : 0 ≤ t := hq.trans hqt
  have hCq : 0<Cq := by dsimp [Cq]; positivity
  have hCp : 1 ≤ Cp := by
    dsimp [Cp]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith)) (Real.one_le_rpow (by norm_num) ht)) hKp
  have hCβ : 0<Cβ := by dsimp [Cβ]; positivity
  have hcard : 0<(Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hX
  have hpoint : ∀ p∈P,∀ r,δ ≤ r  → r ≤ 1  →
      ((P.filter fun z=>min 1 ‖x z-x p‖ ≤ r).card:ℝ) ≤ Kp*P.card*r^q := by
    intro p hp r hr hr1
    by_cases hr' : r<1
    · have he : (P.filter fun z=>min 1 ‖x z-x p‖ ≤ r)=(P.filter fun z=>‖x z-x p‖ ≤ r) := by
        ext z
        simp [min_le_iff,not_le_of_gt hr']
      rw [he]
      have h := hball (x p) r hr
      exact (by simpa [P] using h : ((P.filter fun z=>‖x z-x p‖ ≤ r).card:ℝ) ≤ Kp*P.card*r^t).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hqt) (by positivity))
    · have he : r=1 := le_antisymm hr1 (le_of_not_gt hr')
      rw [he,Real.one_rpow,mul_one]
      exact (show ((P.filter fun z=>min 1 ‖x z-x p‖ ≤ 1).card:ℝ) ≤ P.card by exact_mod_cast Finset.card_filter_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right hKp (Nat.cast_nonneg P.card))
  have hplane : ∀ p : X,∀ W : Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r,δ ≤ r  → r ≤ 1  →
      ((Finset.univ.filter fun z : X=>‖Wᗮ.orthogonalProjection (x z-x p)‖ ≤ r).card:ℝ) ≤ Cp*(Fintype.card X)*r^β := by
    intro p W hW r hr hr1
    have hh := ren_point_plane_profile P x (R/2) δ Kp t (by linarith) hδ hKp ht (fun z _=>hx z)
      (by simpa [P] using hball) (x p) (hx p) W k hW r hr hr1
    have hh' : ((Finset.univ.filter fun z : X=>‖Wᗮ.orthogonalProjection (x z-x p)‖ ≤ r).card:ℝ) ≤ Cp*(Fintype.card X)*r^(t-(k:ℝ)) := by
      exact hh.trans_eq (by dsimp [P,Cp]; ring)
    exact hh'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hβt) (by positivity))
  let f := fun g=>renProjectionPairEnergy δ q P x (u g)
  let e := fun g=>renProjectedWedgeEnergy δ β (k+1) x (u g)
  have hf := ren_projection_pair_mean P x G u hG N q Kp Kq hq hKp hKq hu hpoint hline
  have he := ren_projected_wedge_energy_mean x G u hG hX N k hk β Cp Kβ hβ.le hCp hKβ hu hplane hband
  obtain ⟨S,hSG,hS,hboth⟩ := ren_two_energy_good_axes G f e (Cq*(Fintype.card X:ℝ)^2)
    (Cβ*(Fintype.card X:ℝ)^(k+2)) (by positivity) (by positivity)
    (fun g _=>ren_projection_pair_energy_nonneg δ q hδ P x (u g))
    (fun g _=>ren_projected_wedge_energy_nonneg δ β hδ (k+1) x (u g))
    (by simpa [P,f,Cq] using hf) (by simpa [e,Cβ] using he)
  refine ⟨S,hSG,hS,?_⟩
  intro g hg a ha P' hP' hlarge
  obtain ⟨hfg,heg⟩ := hboth g hg
  have hf' : renProjectionPairEnergy δ q P x (u g) ≤ (4*Cq)*(P.card:ℝ)^2 := by
    exact hfg.trans_eq (by dsimp [P]; ring)
  obtain ⟨P'',hsub,hsize,hball'⟩ := ren_projection_pair_robust_trim δ q (4*Cq) a hδ hq (by positivity) ha P P'
    hP' (Finset.subset_univ _) (by simpa [P] using hlarge) x (u g) hf'
  refine ⟨P'',hsub,hsize,?_,?_⟩
  · intro c r hr
    exact (hball' c r hr).trans_eq (by ring)
  · intro c W hW r hr hr1
    have he' : renProjectedWedgeEnergy δ β (k+1) x (u g) ≤ (4*Cβ)*(Fintype.card X:ℝ)^(k+2) :=
      heg.trans_eq (by ring)
    have hh := ren_projected_wedge_plate_count δ β (4*Cβ) R hδ hβ.le (by positivity) hR k x (u g)
      (hu g (hSG hg)) hx he' c W hW r hr hr1
    have hc : ((P''.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular (u g) (x p)-c)‖ ≤ r).card:ℝ) ≤
      ((Finset.univ.filter fun p : X=>‖Wᗮ.orthogonalProjection (renPerpendicular (u g) (x p)-c)‖ ≤ r).card:ℝ) :=
      by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hN : (Fintype.card X:ℝ) ≤ (2/a)*P''.card := by
      rw [show 2/a*(P''.card:ℝ)=(2*(P''.card:ℝ))/a by ring]
      exact (le_div_iff₀ ha).mpr (by nlinarith [hlarge.trans hsize])
    calc
      _  ≤  _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
      _  ≤  (4*Cβ)*(Fintype.card X:ℝ)^(k+2)*H^β*r^(β/2) := hh
      _  ≤  (4*Cβ)*((2/a)*P''.card)^(k+2)*H^β*r^(β/2) := by
        gcongr
        exact Real.rpow_nonneg (hδ.le.trans hr) _
      _ = _ := by rw [mul_pow]; ring

end
end Falconer
