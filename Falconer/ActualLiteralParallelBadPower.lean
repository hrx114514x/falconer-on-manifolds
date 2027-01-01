import Falconer.ActualParallelThresholdPayment
import Falconer.ActualBModelScalePacket
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual parallel test error on the original sphere fibre. The
real dyadic profile units are converted precisely to the global R
units of the literal regular class. The stationary two-cap constant
and ε collar are fixed before the depths and original classes. -/
theorem actualLiteral_parallel_bad_power
    (n:ℕ) [Fact (Module.finrank ℝ E=n+1)]
    {Ψ:ℝ×(E×E)→ℝ} {O B:Set E} {δ:ℝ} (hδ:0<δ)
    (hO:IsOpen O) (hB:IsOpen B) (hcB:Convex ℝ B)
    (hΨ:ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢB)))
    (hflat:∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hSphere:∀ w:E,‖w‖=1→w∈O)
    (hinv:∀ a∈Ioo (-δ) δ,∀ q₁∈O,∀ q₂∈O,∀ x∈B,
      radialNormalize q₁=radialNormalize q₂→Ψ (a,(q₁,x))=Ψ (a,(q₂,x)))
    (hodd:∀ a∈Ioo (-δ) δ,∀ q∈O,-q∈O→∀ x∈B,Ψ (a,(-q,x))= -Ψ (a,(q,x)))
    (r:ℝ) (hr:closedBall (0:E) r⊆B) :
    ∃ c:ℝ,0<c ∧ ∃ ε:ℝ,0<ε ∧ ε≤δ ∧ ∀ e,0<e→e<ε→
      ∀ {d:ℕ} (basis:OrthonormalBasis (Fin d) ℝ E) (o:E) (C₀:FrostmanCube d)
      (Bfull Rball:ℝ) (hRball:2≤Rball) (hBfull:0≤Bfull) (hBfullR:Bfull≤Rball*C₀.side)
      (σ₀:ℝ) (hσ₀:0<σ₀),∃ N₀:ℕ,∀ {N:ℕ}, N≥N₀→0<N→
      ∀ (p g:ℕ) (hgp:g≤p) (hp:p≤N)
      (leaves:Finset (FrostmanCube.GridLeaf d N)) (a:bCanonicalOccupiedPrefixes leaves p),
      let R := (2:ℝ)^N
      let S := (d:ℝ)/2
      let point := fun j:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre basis o (C₀.descend j.val)
      (∀ j,point j∈closedBall (0:E) r)→
      ∀ (ρ:Measure E) (ν:Measure (DirectionSphere E)) [IsFiniteMeasure ν] (hν:ν univ≤1)
      (m:ℕ→ℝ) (err σ J:ℝ) (herr:0≤err) (hσ:σ₀≤σ) (hJ:0<J),
      (∀ x:E,∀ rr:ℝ, ((2:ℝ)^N)⁻¹ ≤ rr → rr ≤ 1 →
        (ν.map ((↑):DirectionSphere E→E)) (closedBall x rr)≤ENNReal.ofReal (R^σ*rr^S)) →
      (∀ j:bCanonicalOccupiedPrefixes leaves p,ENNReal.ofReal (R^(-m p-err)) ≤
        ρ (suffixPhysicalCube basis o (C₀.descend j.val)))→
      (∀ l∈Finset.Icc g p,∀ j:bCanonicalOccupiedPrefixes leaves p,
        ρ (suffixPhysicalCube basis o (C₀.descend (j.val.take l)))≤ENNReal.ofReal (R^(-m l+err)))→
      ∀ loss:ℕ,2*err+(500*S+4)*σ≤σ*loss→
        ν (retainedPhysicalParallelGood Finset.univ Ψ e point a (Bfull/(2:ℝ)^g)
          (directionTestWidth R σ J 0 p)
          (actualParallelThreshold R σ loss
            (fun g p=>profileIntervalCost (actualDyadicCenteredProfile N d m) p g p) g p:ℝ≥0∞))ᶜ≤
          ENNReal.ofReal (R^(-σ)) := by
  obtain ⟨c,hc,ε,hε,hεδ,H⟩ := actual_canonical_parallel_bad_markov n hδ hO hB hcB hΨ hflat hSphere hinv hodd r hr
  refine ⟨c,hc,ε,hε,hεδ,?_⟩
  intro e he heε d basis o C₀ Bfull Rball hRball hBfull hBfullR σ₀ hσ₀
  let K₀ := (2*(Rball+2)+1)^d
  let A₀ := max 1 ((c/C₀.side)*2)
  let S := (d:ℝ)/2
  have hK₀ : 0≤K₀ := by dsimp [K₀]; positivity
  have hA₀ : 1≤A₀ := le_max_left _ _
  have hS : 0≤S := by positivity
  obtain ⟨N₀,H₀⟩ := actual_parallel_eventual_constants hσ₀ (1+2*K₀*A₀^S)
  refine ⟨N₀,?_⟩
  intro N hN hNp p g hgp hp leaves a
  dsimp only
  intro hpoint ρ ν iν hν m err σ J herr hσ hJ hcap hfine hcoarse loss hloss
  let R := (2:ℝ)^N
  let A := actualDyadicCenteredProfile N d m
  let k := profileIntervalCost A p g p
  let profile := fun g p=>profileIntervalCost A p g p
  let point := fun j:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre basis o (C₀.descend j.val)
  let width := directionTestWidth R σ J 0 p
  let w := 2*R^(500*σ)
  let Aval := A₀*R^(500*σ)
  let T := actualParallelThreshold R σ loss profile g p
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := by positivity
  have hσp : 0<σ := hσ₀.trans_le hσ
  have hNp' : (N:ℝ)≠0 := by positivity
  have hscale (a:ℝ) : (2:ℝ)^((N:ℝ)*a)=R^a := by
    change _=((2:ℝ)^N)^a
    rw [←Real.rpow_natCast (2:ℝ) N,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  have hcap' : ∀ x:E,∀ rr:ℝ, (2:ℝ)^(-(N:ℝ)) ≤ rr → rr ≤ 1 →
      (ν.map ((↑):DirectionSphere E→E)) (closedBall x rr)≤ENNReal.ofReal (R^σ*rr^S) := by
    simpa [R,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,S] using hcap
  have hwidth : width≤w*(2:ℝ)^(-(p:ℝ)) := by
    dsimp [width,w,directionTestWidth]
    simp
    ring_nf
    exact le_rfl
  have hK := H e he heε hgp hp basis o C₀ leaves a hpoint ρ ν hν
    (fun j=>(N:ℝ)*m j) (err:=(N:ℝ)*err) (S:=S) (Ccap:=R^σ)
    (A:=Aval) (k:=(N:ℝ)*k) (w:=w) (width:=width)
    (Bfull:=Bfull) (Rball:=Rball)
    (by positivity) hS (Real.one_le_rpow hR hσp.le)
    (one_le_mul_of_one_le_of_one_le hA₀ (Real.one_le_rpow hR (by positivity)))
    (by
      dsimp [w,Aval,A₀]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (by positivity) hRball hBfull hBfullR hwidth hcap'
    (by
      intro j
      dsimp only
      rw [←show (N:ℝ)*(-m p-err)= -((N:ℝ)*m p)-N*err by ring,hscale]
      exact hfine j)
    (by
      intro l hl j
      dsimp only
      rw [←show (N:ℝ)*(-m l+err)= -((N:ℝ)*m l)+N*err by ring,hscale]
      exact hcoarse l hl j)
    (by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      obtain ⟨u,hu,heq⟩ := depthMinimumValue_spec A hgp
      have hcost : A p-A j≤k := by
        dsimp [k,profileIntervalCost]
        rw [heq]
        linarith [hu.2.2 j hj'.1 hj'.2]
      have hEq (z:ℕ) : (N:ℝ)*A z=(N:ℝ)*m z-S*(z:ℝ) := by
        dsimp [A,actualDyadicCenteredProfile,S]; field_simp; ring
      have hh := mul_le_mul_of_nonneg_left hcost (show 0≤(N:ℝ) by positivity)
      rw [mul_sub,hEq,hEq] at hh
      exact hh)
    (T:ℝ≥0∞)
  have hmark : (T:ℝ≥0∞)*ν (retainedPhysicalParallelGood Finset.univ Ψ e point a (Bfull/(2:ℝ)^g)
      width (T:ℝ≥0∞))ᶜ≤1+((Finset.Icc g p).card:ℝ≥0∞)*
        ENNReal.ofReal ((K₀*R^(2*err))*(2*R^σ*Aval^S)*R^k) := by
    rw [show 2*((N:ℝ)*err)=(N:ℝ)*(2*err) by ring,hscale,hscale] at hK
    exact hK
  have hconst : 1+2*K₀*A₀^S≤R^σ :=
    (H₀ N hN).1.trans (Real.rpow_le_rpow_of_exponent_le hR hσ)
  have hcount : ((Finset.Icc g p).card:ℝ)≤R^σ := by
    have hh : (Finset.Icc g p).card≤N+1 := by rw [Nat.card_Icc]; omega
    exact (by exact_mod_cast hh : ((Finset.Icc g p).card:ℝ)≤(N:ℝ)+1).trans
      ((H₀ N hN).2.trans (Real.rpow_le_rpow_of_exponent_le hR hσ))
  exact canonical_parallel_exception_payment hR hσp.le (profileIntervalCost_nonneg A hgp le_rfl)
    (by positivity : 0≤2*err) hS hK₀ (zero_le_one.trans hA₀) loss profile g p rfl
    (by change 2*err+(500*S+4)*σ≤σ*loss at hloss; convert hloss using 1 <;> ring) hconst (Finset.Icc g p).card hcount
    (by positivity : 0≤K₀*R^(2*err)) (by positivity : 0≤R^σ) (by positivity : 0≤Aval)
    le_rfl le_rfl le_rfl _ hmark
end
end Falconer
