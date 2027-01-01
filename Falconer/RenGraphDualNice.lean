import Falconer.RenActualPointCubeTests
import Falconer.RenNiceSlack
import Falconer.RenActualBushPlateBridge
import Falconer.RenAffinePlateSum

/-! Exact graph-tag nice configurations for the dual Furstenberg
incidence lower bound (Ren 1.8). This is distinct from the primal
per-tube-rich Furstenberg assertion (Ren 3.5). The lower bound remains
explicit here; all finite selection and normalization steps below
are proved without it. -/
namespace Falconer
noncomputable section
open Classical Set Metric Finset Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual graph local family tests, restricted to true physical
contained tubes. The affine centre is arbitrary. -/
def renGraphLocalPlateTest (b : OrthonormalBasis (Fin d) ℝ E)
    (δ e : ℝ) (c : E) (W : Submodule ℝ E) (r : ℝ)
    (F : Finset (RenGraphNetTube d)) : Finset (RenGraphNetTube d) :=
  renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ) (fun t => t.physicalAxis b δ)
    e Wᗮ.orthogonalProjection c r

/-- The actual coordinate cube test used by the nice configuration. -/
def renGraphPointCubeCount (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (P : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (r : ℝ) : ℕ :=
  (P.filter fun p => (renPhysicalCell b o δ p∩
        {x | ∀ i, c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty).card

/-- Explicit remaining dual incidence inequality for the actual rounded
graph tags, with fixed physical enlargement constants. It requires
point-wise equal-degree rich families, not per-tube longitudinally
rich families. This is the deep lower bound, not assumed by any of the
sampling or finite normalization theorems. -/
def renGraphDualNiceLowerAt (b : OrthonormalBasis (Fin d) ℝ E) (N M : ℕ)
    (q t κ ε B Cwidth : ℝ) : Prop :=
  let R := (2:ℝ)^N
  let δ := renDepthRadius N
  ∀ (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ),
    P.Nonempty → 0<D →
    (∀ p∈P, ‖renSampleCellCorner b o δ p‖≤B) →
    (∀ t∈T, t.canonical ∧ ∀ i, |t.sl δ i|≤2) →
    (∀ p∈P, F p⊆T ∧ (F p).card=D ∧
      ∀ t∈F p, t.hit δ (Cwidth*δ) (RenGraphNetTube.gridPoint o δ p)) →
    (∀ c r, δ≤r → r≤1 → (renGraphPointCubeCount b o δ P c r:ℝ)≤R^ε*P.card*r^t) →
    (∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
      ∀ r, δ≤r → r≤1 → ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
        c W r (F p)).card:ℝ)≤R^ε*D*r^q) →
    (∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=M →
      ∀ r, δ≤r → r≤1 → ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
        c W r (F p)).card:ℝ)≤R^ε*D*r^κ) →
    R^(2*q+ε)≤(T.card:ℝ)

private abbrev RenGraphCubeTestIndex (d : ℕ) (δ : ℝ) :=
  {v : (Fin d → ℝ) × ℝ // δ≤v.2}



/-- The exact selected geometric samples need only have the
checked original point cube loss K R^8u, tube plate loss K R^9u,
and total family upper bound K R^(2q+u). The finite nice-config
thinning pays every prefactor and the degree logarithm, then the
explicit dual lower bound yields contradiction. -/
theorem renGraph_eventual_dual_contradiction
    (b : OrthonormalBasis (Fin d) ℝ E) (M : ℕ)
    (q t κ u ε K B Cwidth : ℝ) (hq : 0≤q) (ht : 0≤t) (hκ : 0≤κ)
    (hu : 0<u) (hε : 10*u<ε) (hK : 1≤K) :
    ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
        (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)),
      let R := (2:ℝ)^N
      let δ := renDepthRadius N
      renGraphDualNiceLowerAt b N M q t κ ε B Cwidth →
      P.Nonempty →
      (∀ p∈P, ‖renSampleCellCorner b o δ p‖≤B) →
      (∀ t∈T, t.canonical ∧ ∀ i, |t.sl δ i|≤2) →
      (∀ p∈P, (F p).Nonempty ∧ F p⊆T ∧
        ∀ t∈F p, t.hit δ (Cwidth*δ) (RenGraphNetTube.gridPoint o δ p)) →
      (T.card:ℝ)≤K*R^(2*q+u) →
      (∀ c r, δ≤r → (renGraphPointCubeCount b o δ P c r:ℝ)≤K*R^(8*u)*P.card*r^t) →
      (∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
        ∀ r, δ≤r → ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
          c W r (F p)).card:ℝ)≤K*R^(9*u)*(F p).card*r^q) →
      (∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=M →
        ∀ r, δ≤r → ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
          c W r (F p)).card:ℝ)≤K*R^(9*u)*(F p).card*r^κ) →
      False := by
  classical
  obtain ⟨N₀,hN₀⟩ := ren_eventual_nice_slack q u ε K hq hu hε hK
  refine ⟨N₀,?_⟩
  intro N hN o P T F R δ hdeep hP hbound hcanon hhit hT hpoint hplate1 hplateM
  have hδ : 0<δ := renDepthRadius_pos N
  obtain ⟨P',F',D,hP',hsub,hD,hPsize,hF',hTsub,hFsize⟩ := ren_nice_dyadic_degree P T F hP
    (fun p hp => ⟨(hhit p hp).1,(hhit p hp).2.1⟩)
  let T' := P'.biUnion F'
  have hT' : T'⊆T := hTsub
  have hT'_size : (T'.card:ℝ)≤T.card := by exact_mod_cast Finset.card_le_card hT'
  obtain ⟨hpointloss,htubeloss,hsmall⟩ := hN₀ N hN T.card hT
  have hPsize' : (P.card:ℝ)≤((Nat.log 2 T.card+1:ℕ):ℝ)*P'.card := by exact_mod_cast hPsize
  have hsmall' : (T'.card:ℝ)<R^(2*q+ε) := hT'_size.trans_lt hsmall
  apply (not_lt_of_ge ?_) hsmall'
  apply hdeep o P' T' F' D hP' hD
  · exact fun p hp => hbound p (hsub hp)
  · exact fun t ht => hcanon t (hT' ht)
  · intro p hp
    obtain ⟨hFp,hD,_⟩ := hF' p hp
    exact ⟨hFsize p hp,hD,fun t ht => (hhit p (hsub hp)).2.2 t (hFp ht)⟩
  · intro c r hr hr1
    have hc : (renGraphPointCubeCount b o δ P' c r:ℝ)≤
        renGraphPointCubeCount b o δ P c r := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    calc
      _ ≤ _ := hc
      _ ≤ _ := hpoint c r hr
      _ ≤ K*R^(8*u)*(((Nat.log 2 T.card+1:ℕ):ℝ)*P'.card)*r^t := by
        gcongr; exact Real.rpow_nonneg (hδ.le.trans hr) _
      _ = (K*((Nat.log 2 T.card+1:ℕ):ℝ)*R^(8*u))*P'.card*r^t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpointloss (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hδ.le.trans hr) _)
  · intro p hp c W hW r hr hr1
    obtain ⟨hFp,hD,hdeg⟩ := hF' p hp
    have hc : ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
        c W r (F' p)).card:ℝ)≤(renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
        c W r (F p)).card := by
      unfold renGraphLocalPlateTest renPlateTubeBand
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hFp)
    have hdeg' : ((F p).card:ℝ)≤2*(D:ℝ) := by exact_mod_cast hdeg.le
    calc
      _ ≤ _ := hc
      _ ≤ _ := hplate1 p (hsub hp) c W hW r hr
      _ ≤ K*R^(9*u)*(2*(D:ℝ))*r^q := by gcongr; exact Real.rpow_nonneg (hδ.le.trans hr) _
      _ = (2*K*R^(9*u))*D*r^q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htubeloss (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hδ.le.trans hr) _)
  · intro p hp c W hW r hr hr1
    obtain ⟨hFp,hD,hdeg⟩ := hF' p hp
    have hc : ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
        c W r (F' p)).card:ℝ)≤(renGraphLocalPlateTest b δ ((2*(d:ℝ)*(Cwidth+1))*δ)
        c W r (F p)).card := by
      unfold renGraphLocalPlateTest renPlateTubeBand
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hFp)
    have hdeg' : ((F p).card:ℝ)≤2*(D:ℝ) := by exact_mod_cast hdeg.le
    calc
      _ ≤ _ := hc
      _ ≤ _ := hplateM p (hsub hp) c W hW r hr
      _ ≤ K*R^(9*u)*(2*(D:ℝ))*r^κ := by gcongr; exact Real.rpow_nonneg (hδ.le.trans hr) _
      _ = (2*K*R^(9*u))*D*r^κ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htubeloss (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hδ.le.trans hr) _)

end
end Falconer
