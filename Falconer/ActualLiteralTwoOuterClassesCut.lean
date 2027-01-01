import Falconer.ActualLiteralRegularFamilyUniform
import Falconer.ActualOuterProfileSelection
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The actual original class labels and exact occupied terminal leaves,
with the genuine normalized model profile attached to every class. -/
structure ActualLiteralOuterClasses (E : Type) (d N : ℕ) where
  ids : Finset (List ℕ)
  X : List ℕ→Set E
  m : List ℕ→ℕ→ℝ
  leaves : List ℕ→Finset (FrostmanCube.GridLeaf d N)
def ActualLiteralOuterClasses.Good {d N:ℕ}
    (P : ActualLiteralOuterClasses E d N)
    (b : OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ:Measure E) (s err σ κ:ℝ) : Prop :=
  let R := (2:ℝ)^N
  let A := fun t=>actualDyadicCenteredProfile N d (P.m t)
  (P.ids.card:ℝ)≤R^(σ/4) ∧
  μ (⋃ t∈P.ids,P.X t)ᶜ≤ENNReal.ofReal (R^(-σ/2)) ∧
  (∀ t∈P.ids,∀ u∈P.ids,t≠u→Disjoint (P.X t) (P.X u)) ∧
  ∀ t∈P.ids,
    let α := chargedOriginalClassLaw μ (P.X t)
    MeasurableSet (P.X t) ∧ P.X t⊆suffixPhysicalCube b o C ∧ 0<μ (P.X t) ∧
    ((μ (P.X t))⁻¹).toReal≤R^σ ∧
    P.X t=literalCanonicalClassSupport b o C (P.leaves t) ∧
    IsProbabilityMeasure α ∧ (∀ᵐ x ∂α,x∈literalCanonicalClassSupport b o C (P.leaves t)) ∧
    (∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
      α (suffixPhysicalCube b o (C.descend p))≤ENNReal.ofReal (R^(-P.m t a+err))) ∧
    (∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→(∃ l∈P.leaves t,l.val.take a=p)→
      ENNReal.ofReal (R^(-P.m t a-err))≤α (suffixPhysicalCube b o (C.descend p))) ∧
    (P.m t 0=0 ∧ ∀ a c:ℕ,a≤c→0 ≤ P.m t c-P.m t a ∧ P.m t c-P.m t a≤(d:ℝ)/N*((c:ℝ)-a)) ∧
    A t 0=0 ∧ (∀ i j:ℕ,i≤j→|A t j-A t i|≤(d:ℝ)/N*((j:ℝ)-i)) ∧
    ∀ j≤N,(s-(d:ℝ)/2)*((j:ℝ)/N)-(err+σ+κ)≤A t j

/-- The actual two endpoint class families are selected from their
literal original measures on the common half-open root. Every pair has
the same canonical last-small-profile cutoff, before any outer tests
or shell symbols are chosen; the lower bound on c and the two true
remaining interval potential bounds follow from genuine profiles. -/
theorem actualLiteral_two_outer_classes_with_cut
    {d:ℕ} (hd:0<d) (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμroot:μ (suffixPhysicalCube b o C)=1) (hνroot:ν (suffixPhysicalCube b o C)=1)
    (s err σ κ β:ℝ) (hs:(d:ℝ)/2<s) (herr:0<err) (hσ:0<σ) (hσ1:σ≤1) (hκ:0<κ) (hβ:0<β)
    (hsmall:β+(err+σ+κ)<(s-(d:ℝ)/2)/4)
    (hμ:FrostmanBound μ s) (hν:FrostmanBound ν s) :
    ∃ N₀:ℕ,∀ N≥N₀,0<N ∧
      ∃ P Q:ActualLiteralOuterClasses E d N,
      P.Good b o C μ s err σ κ ∧ Q.Good b o C ν s err σ κ ∧
      ∃ cut : List ℕ→List ℕ→ℕ,∀ i∈P.ids,∀ j∈Q.ids,
        let A := actualDyadicCenteredProfile N d (P.m i)
        let B := actualDyadicCenteredProfile N d (Q.m j)
        let c := cut i j
        0<c ∧ 4*c<N ∧ c≤N ∧ min (A c) (B c)≤β ∧
        (∀ k≤N,c<k→β<A k ∧ β<B k) ∧
        β*(N:ℝ)/(2*(d:ℝ))≤(c:ℝ) ∧
        (∀ k,c≤k→k≤N→β-(d:ℝ)/(N:ℝ)≤A k ∧ β-(d:ℝ)/(N:ℝ)≤B k) ∧
        min (profileIntervalCost A c 0 c) (profileIntervalCost B c 0 c)≤β+(err+σ+κ) ∧
        (∀ l≥(0:ℝ),∀ h:ℕ,
          2*β-2*((d:ℝ)/(N:ℝ)) ≤ intervalPotential A l h c N ∧
          2*β-2*((d:ℝ)/(N:ℝ)) ≤ intervalPotential B l h c N) := by
  classical
  obtain ⟨J,hJ,N₁,hL⟩ := actualLiteral_regular_family_uniform hd b o C μ hμroot s err σ κ herr hσ hσ1 hκ hμ
  obtain ⟨J',hJ',N₂,hR⟩ := actualLiteral_regular_family_uniform hd b o C ν hνroot s err σ κ herr hσ hσ1 hκ hν
  obtain ⟨N₃,hN₃⟩ := exists_nat_ge (2*(d:ℝ)/β)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN
  obtain ⟨hNp,I,X,m,leaves,hpoly,hI,hLoss,hDis,hClass⟩ := hL N (by omega)
  obtain ⟨_,I',X',m',leaves',hpoly',hI',hLoss',hDis',hClass'⟩ := hR N (by omega)
  let P : ActualLiteralOuterClasses E d N := ⟨I,X,m,leaves⟩
  let Q : ActualLiteralOuterClasses E d N := ⟨I',X',m',leaves'⟩
  have hP : P.Good b o C μ s err σ κ := ⟨hI,hLoss,hDis,hClass⟩
  have hQ : Q.Good b o C ν s err σ κ := ⟨hI',hLoss',hDis',hClass'⟩
  have hlarge : 2*(d:ℝ)≤β*(N:ℝ) := by
    have hN' : (N₃:ℝ)≤N := by exact_mod_cast (show N₃≤N by omega)
    have hh := (div_le_iff₀ hβ).mp (hN₃.trans hN')
    nlinarith
  have hchoose : ∀ i∈P.ids,∀ j∈Q.ids,∃ c:ℕ,
      let A := actualDyadicCenteredProfile N d (P.m i)
      let B := actualDyadicCenteredProfile N d (Q.m j)
      0<c ∧ 4*c<N ∧ c≤N ∧ min (A c) (B c)≤β ∧
        (∀ k≤N,c<k→β<A k ∧ β<B k) ∧
        β*(N:ℝ)/(2*(d:ℝ))≤(c:ℝ) ∧
        (∀ k,c≤k→k≤N→β-(d:ℝ)/(N:ℝ)≤A k ∧ β-(d:ℝ)/(N:ℝ)≤B k) ∧
        min (profileIntervalCost A c 0 c) (profileIntervalCost B c 0 c)≤β+(err+σ+κ) ∧
        (∀ l≥(0:ℝ),∀ h:ℕ,
          2*β-2*((d:ℝ)/(N:ℝ)) ≤ intervalPotential A l h c N ∧
          2*β-2*((d:ℝ)/(N:ℝ)) ≤ intervalPotential B l h c N) := by
    intro i hi j hj
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hA0,hALip,hAG⟩ := hClass i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hB0,hBLip,hBG⟩ := hClass' j hj
    let A := actualDyadicCenteredProfile N d (P.m i)
    let B := actualDyadicCenteredProfile N d (Q.m j)
    have hdR : 0<(d:ℝ) := by exact_mod_cast hd
    have hχ : 0<s-(d:ℝ)/2 := sub_pos.mpr hs
    have he : 0≤err+σ+κ := by positivity
    obtain ⟨c,hcN,hsmallc,hnxt,hclow,hcup,hpost,hcost⟩ := actual_outer_profile_cutoff A B N d (s-(d:ℝ)/2) β (err+σ+κ)
      hNp hdR hχ hβ he hsmall hlarge hA0 hB0 hALip hBLip
      (fun k hk=>by have hh := hAG k hk; dsimp [A,P]; convert hh using 1 <;> ring)
      (fun k hk=>by have hh := hBG k hk; dsimp [B,Q]; convert hh using 1 <;> ring)
    have hcpR : 0<(c:ℝ) := (by positivity : 0<β*(N:ℝ)/(2*(d:ℝ))).trans_le hclow
    have hcp : 0<c := by exact_mod_cast hcpR
    have hcupN : 4*c<N := by exact_mod_cast hcup
    refine ⟨c,hcp,hcupN,hcN,hsmallc,hnxt,hclow,hpost,hcost,?_⟩
    intro l hl h
    have H := actual_outer_profile_potentials A B l β ((d:ℝ)/N) h hcN hl hpost
    exact H
  choose c hC using hchoose
  let cut := fun i j:List ℕ=>if hi:i∈P.ids then if hj:j∈Q.ids then c i hi j hj else 0 else 0
  exact ⟨hNp,P,Q,hP,hQ,cut,fun i hi j hj=>by simpa [cut,hi,hj] using hC i hi j hj⟩
end
end Falconer
