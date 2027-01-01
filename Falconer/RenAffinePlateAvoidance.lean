import Falconer.RenAffinePlateCut

/-! Compare the actual affine-band count to the actual retained
far-neighbour union. This supplies the point-selection avoidance
estimate before any wedge/Kakeya argument. -/
namespace Falconer
noncomputable section
open Set Finset
variable {d : ℕ} {α β W : Type*} [DecidableEq α] [DecidableEq β]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Specialize the finite retained-bush charge to the scalar exponent
closure with q=2d, exactly the geometric pair multiplicity power. -/
theorem renPlate_retained_bush_lower {R ε s cT CP Cpair : ℝ}
    (hR : 0<R) (hcT : 0<cT) (hCP : 0<CP) (hCpair : 0<Cpair)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (hP : P.Nonempty) (hT : T.Nonempty)
    (Far : α → α → Prop) [DecidableRel Far]
    (hTsize : cT*R^(2*s-ε)≤(T.card:ℝ))
    (hPsize : (P.card:ℝ)≤CP*R^(s+1+ε))
    (hRich : (T.card:ℝ)*R^(1-ε)≤renBushInc P T (fun p t => (p,t)∈E))
    (hNear : ∀ p∈renBushCenters P T (fun p t => (p,t)∈E),
      ∀ t∈renBushTcut P T (fun p t => (p,t)∈E), (p,t)∈E →
        (((renBushPcut P T (fun p t => (p,t)∈E)).filter
          fun q => (q,t)∈E ∧ ¬Far p q).card:ℝ) ≤
          renBushInc P T (fun p t => (p,t)∈E)/(8*(T.card:ℝ)))
    (hPair : ∀ p∈P, ∀ q∈P, Far p q →
      ((T.filter fun t => (p,t)∈E ∧ (q,t)∈E).card:ℝ) ≤ Cpair*R^(2*(2*(d:ℝ))*ε))
    (p : α) (hp : p∈renBushCenters P T (fun p t => (p,t)∈E)) :
    let U := renBushFarUnion (renBushPcut P T (fun p t => (p,t)∈E))
      ((renBushTcut P T (fun p t => (p,t)∈E)).filter fun t => (p,t)∈E)
      (fun q t => (q,t)∈E) (Far p)
    ((1/(32*Cpair))*cT/CP)*R^(s+1-renFurstBushLoss (2*(d:ℝ))*ε)≤(U.card:ℝ) := by
  classical
  let U := renBushFarUnion (renBushPcut P T (fun p t => (p,t)∈E))
    ((renBushTcut P T (fun p t => (p,t)∈E)).filter fun t => (p,t)∈E)
    (fun q t => (q,t)∈E) (Far p)
  let I := renBushInc P T (fun p t => (p,t)∈E)
  let C := Cpair*R^(2*(2*(d:ℝ))*ε)
  have hp0 : 0<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have ht0 : 0<(T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hC : 0<C := by dsimp [C]; positivity
  have hlow := renBush_retained_far_lower P T (fun p t => (p,t)∈E) Far hP hT hC hNear hPair p hp
  change I^2/(32*(P.card:ℝ)*T.card*C)≤(U.card:ℝ) at hlow
  have hm := (div_le_iff₀ (by positivity : 0<32*(P.card:ℝ)*T.card*C)).mp hlow
  have hB : (1/(32*Cpair))*I^2*R^(-2*(2*(d:ℝ))*ε)≤(U.card:ℝ)*(P.card:ℝ)*T.card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<32*C)
    calc
      _ = I^2 := by
        dsimp [C]
        rw [show -2*(2*(d:ℝ))*ε=-(2*(2*(d:ℝ))*ε) by ring,Real.rpow_neg hR.le]
        field_simp [(Real.rpow_pos_of_pos hR (2*(2*(d:ℝ))*ε)).ne',hCpair.ne']
        <;> (try ring) <;> simp
      _ ≤ (U.card:ℝ)*(32*(P.card:ℝ)*T.card*C) := hm
      _ = _ := by ring
  exact renFurst_far_union_bound hR hcT hCP (by positivity) (Nat.cast_nonneg _)
    hTsize hRich hPsize hB

/-- The selected affine span band meets at most half of the actual
retained far-neighbour union at each center. The fixed threshold
charges all constants, including the dyadic logarithm. -/
theorem renPlate_retained_avoidance {R δ : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N)
    (hδeq : δ=R⁻¹)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (hP : P.Nonempty) (hT : T.Nonempty)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s|≤1 ∧ ‖x p-(b t+s • v t)‖≤(H:ℝ)*δ)
    (A ε κ s CP cT Cpair : ℝ) (hA : 1≤A) (hε : 0<ε) (hκ : 0<κ) (hκ1 : κ≤1)
    (hCP : 0<CP) (hcT : 0<cT) (hCpair : 0<Cpair)
    (hsmall : renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1)
    (hRich : (T.card:ℝ)*R^(1-ε)≤renBushInc P T (fun p t => (p,t)∈E))
    (hPsize : (P.card:ℝ)≤CP*R^(s+1+ε)) (hTsize : cT*R^(2*s-ε)≤(T.card:ℝ))
    (hPlate : ∀ w : ℝ, 0<w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ)
    (Far : α → α → Prop) [DecidableRel Far]
    (hNear : ∀ p∈renBushCenters P T (fun p t => (p,t)∈E),
      ∀ t∈renBushTcut P T (fun p t => (p,t)∈E), (p,t)∈E →
        (((renBushPcut P T (fun p t => (p,t)∈E)).filter
          fun q => (q,t)∈E ∧ ¬Far p q).card:ℝ) ≤
          renBushInc P T (fun p t => (p,t)∈E)/(8*(T.card:ℝ)))
    (hPair : ∀ p∈P, ∀ q∈P, Far p q →
      ((T.filter fun t => (p,t)∈E ∧ (q,t)∈E).card:ℝ) ≤ Cpair*R^(2*(2*(d:ℝ))*ε))
    (hScale : 2*(renPlateAbsoluteConstant d H A*CP*(1+ε⁻¹)) ≤
      ((1/(32*Cpair))*cT/CP)*R^ε)
    (p : α) (hp : p∈renBushCenters P T (fun p t => (p,t)∈E)) :
    let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
    let U := renBushFarUnion (renBushPcut P T (fun p t => (p,t)∈E))
      ((renBushTcut P T (fun p t => (p,t)∈E)).filter fun t => (p,t)∈E)
      (fun q t => (q,t)∈E) (Far p)
    (U.card:ℝ)/2≤((U.filter fun z => ρ<‖L (x z-h)‖).card:ℝ) := by
  classical
  let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
  let S := renBushPcut P T (fun p t => (p,t)∈E)
  let U := renBushFarUnion S
    ((renBushTcut P T (fun p t => (p,t)∈E)).filter fun t => (p,t)∈E)
    (fun q t => (q,t)∈E) (Far p)
  let C := renPlateAbsoluteConstant d H A*CP*(1+ε⁻¹)
  let c := (1/(32*Cpair))*cT/CP
  let a := s+1-renFurstBushLoss (2*(d:ℝ))*ε
  have hR : 0<R := by rw [hRN]; positivity
  have hband := renPlatePcut_selected N hRN hδeq P T E hP hT x hinj b v h L hL hv H hInc
    A ε κ s CP hA hε hκ hκ1 hCP.le hsmall hRich hPsize hPlate
  have hbush := renPlate_retained_bush_lower (d:=d) hR hcT hCP hCpair P T E hP hT
    Far hTsize hPsize hRich hNear hPair p hp
  change ((renPlatePointBand S x L h ρ).card:ℝ) ≤
    C*R^(s+1-(renFurstBushLoss (2*(d:ℝ))+1)*ε) at hband
  rw [show s+1-(renFurstBushLoss (2*(d:ℝ))+1)*ε=a-ε by dsimp [a]; ring] at hband
  change c*R^a≤(U.card:ℝ) at hbush
  have hp : R^ε*R^(a-ε)=R^a := by rw [← Real.rpow_add hR]; congr 1; ring
  have hhalf : C*R^(a-ε)≤(U.card:ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg hR.le (a-ε))
    change 2*C*R^(a-ε) ≤ c*R^ε*R^(a-ε) at hh
    rw [mul_assoc c,hp] at hh
    linarith
  have hU : U⊆S := renBushFarUnion_subset _ _ _ _
  have hbin : renPlatePointBand U x L h ρ ⊆ renPlatePointBand S x L h ρ :=
    Finset.filter_subset_filter _ hU
  have hinc : ((renPlatePointBand U x L h ρ).card:ℝ)≤(U.card:ℝ)/2 :=
    (show ((renPlatePointBand U x L h ρ).card:ℝ)≤(renPlatePointBand S x L h ρ).card by
      exact_mod_cast Finset.card_le_card hbin).trans (hband.trans hhalf)
  have hsplit : ((renPlatePointBand U x L h ρ).card:ℝ)+
      ((U.filter fun z => ρ<‖L (x z-h)‖).card:ℝ)=(U.card:ℝ) := by
    have hh := Finset.filter_card_add_filter_neg_card_eq_card (s:=U)
      (fun z => ‖L (x z-h)‖≤ρ)
    have hh' : (renPlatePointBand U x L h ρ).card+
        (U.filter fun z => ρ<‖L (x z-h)‖).card=U.card := by
      simpa [renPlatePointBand,not_le] using hh
    exact_mod_cast hh'
  change (U.card:ℝ)/2≤((U.filter fun z => ρ<‖L (x z-h)‖).card:ℝ)
  linarith

end
end Falconer
