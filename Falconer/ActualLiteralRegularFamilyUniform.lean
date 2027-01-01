import Falconer.ActualLiteralRegularFamily
import Falconer.ActualLiteralOriginalRegularProfile
import Falconer.ActualLiteralRegularFamilyRate
import Falconer.ActualLiteralFixedRegularMesh
import Falconer.Frostman
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed regular mesh and original Frostman constant are chosen
before all dyadic depths. Every retained original class has its
literal support, exact normalized shell profile, centered growth,
global Lipschitz control and loss bound. -/
theorem actualLiteral_regular_family_uniform
    {d:ℕ} (hd:0<d) (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ:Measure E) [IsProbabilityMeasure μ] (hroot:μ (suffixPhysicalCube b o C)=1)
    (s err lam κ:ℝ) (herr:0<err) (hlam:0<lam) (hlam1:lam≤1) (hκ:0<κ)
    (hF:FrostmanBound μ s) :
    ∃ J>0, ∃ N₀:ℕ,∀ N≥N₀,
      0<N ∧ ∃ (I:Finset (List ℕ)) (X:List ℕ→Set E)
        (m:List ℕ→ℕ→ℝ) (leaves:List ℕ→Finset (FrostmanCube.GridLeaf d N)),
      let R := (2:ℝ)^N
      let A := fun t=>actualDyadicCenteredProfile N d (m t)
      I.card≤((d+2)*N+1)^(J+1) ∧
      ((I.card:ℕ):ℝ)≤R^(lam/4) ∧
      μ (⋃ t∈I,X t)ᶜ≤ENNReal.ofReal (R^(-lam/2)) ∧
      (∀ t∈I,∀ u∈I,t≠u→Disjoint (X t) (X u)) ∧
      ∀ t∈I,
        let α := chargedOriginalClassLaw μ (X t)
        MeasurableSet (X t) ∧ X t⊆suffixPhysicalCube b o C ∧ 0<μ (X t) ∧
        ((μ (X t))⁻¹).toReal≤R^lam ∧
        X t=literalCanonicalClassSupport b o C (leaves t) ∧
        IsProbabilityMeasure α ∧ (∀ᵐ x ∂α,x∈literalCanonicalClassSupport b o C (leaves t)) ∧
        (∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
          α (suffixPhysicalCube b o (C.descend p))≤ENNReal.ofReal (R^(-m t a+err))) ∧
        (∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→(∃ l∈leaves t,l.val.take a=p)→
          ENNReal.ofReal (R^(-m t a-err))≤α (suffixPhysicalCube b o (C.descend p))) ∧
        (m t 0=0 ∧ ∀ a c:ℕ,a≤c→0 ≤ m t c-m t a ∧ m t c-m t a≤(d:ℝ)/N*((c:ℝ)-a)) ∧
        A t 0=0 ∧ (∀ i j:ℕ,i≤j→|A t j-A t i|≤(d:ℝ)/N*((j:ℝ)-i)) ∧
        ∀ j≤N,(s-(d:ℝ)/2)*((j:ℝ)/N)-(err+lam+κ)≤A t j := by
  classical
  obtain ⟨K,hK,hF⟩ := hF
  obtain ⟨J,hJ,N₁,hN₁⟩ := actualLiteral_fixed_regular_mesh_budget d err herr
  obtain ⟨N₂,hN₂⟩ := actualLiteralRegularFamilyRate d J hlam hlam1
  obtain ⟨N₃,hN₃⟩ := actualLiteral_dyadic_poly_absorb
    (C:=K*(Real.sqrt d*C.side)^s) (mul_nonneg hK (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) C.pos.le) _)) hκ 0
  refine ⟨J,hJ,max N₁ (max N₂ N₃),?_⟩
  intro N hN
  let depth := actualLiteralFixedRegularDepth N J
  let M := (d+2)*N
  let R := (2:ℝ)^N
  let μc := μ.map (nearShellCoordinates b o)
  let S := (FrostmanCube.actualAllGridLeaves d N).filter
    (fun l=>((2:ℝ)^M)⁻¹≤C.originalLeafWeight μc l)
  let label := regularTreeLabel S (fun i=>FrostmanCube.meshNode depth (i+1))
    (FrostmanCube.meshNode depth) (fun l=>regularMassBin M (C.originalLeafWeight μc l)) J
  let leaves := fun t:List ℕ=>S.filter (fun l=>label l=t)
  let X := fun t:List ℕ=>literalCanonicalClassSupport b o C (leaves t)
  let I := (S.image label).filter (fun t=>R^(-lam)≤(μ (X t)).toReal)
  obtain ⟨hNp,hNJ,h0,hend,hmono,hstrict,herrmesh⟩ := hN₁ N (by omega)
  obtain ⟨hX,hrep,hw,hdis,hcard,hloss⟩ := actualLiteralRegularFamily b o C μ hroot depth J h0 hmono lam hlam.le
  change (∀ t∈I,MeasurableSet (X t) ∧ X t⊆suffixPhysicalCube b o C ∧ 0<μ (X t) ∧
    ((μ (X t))⁻¹).toReal≤R^lam) at hX
  change (∀ t∈I,∃ ref∈S,label ref=t ∧ X t=literalCanonicalClassSupport b o C
    (C.actualRegularClassLeaves μc S depth M J ref)) at hrep
  change I.card≤((d+2)*N+1)^(J+1) at hcard
  choose ref href hlabel hclass using hrep
  let m := fun t:List ℕ=> if ht:t∈I then actualRegularNormalizedModelProfile N depth J
    (C.actualMeshBranchBin μc S depth M (ref t ht)) else 0
  obtain ⟨hRate,hLossRate⟩ := hN₂ N (by omega)
  refine ⟨hNp,I,X,m,leaves,hcard,?_,?_,hdis,?_⟩
  · exact (by exact_mod_cast hcard : (I.card:ℝ)≤((((d+2)*N+1:ℕ):ℝ)^(J+1))).trans hRate
  · exact hloss.trans (ENNReal.ofReal_le_ofReal hLossRate)
  · intro t ht
    obtain ⟨hXm,hXsub,hpos,hweight⟩ := hX t ht
    let ref₀ := ref t ht
    let B := C.actualMeshBranchBin μc S depth M ref₀
    have hm : m t=actualRegularNormalizedModelProfile N depth J B := dif_pos ht
    have hleaves : leaves t=C.actualRegularClassLeaves μc S depth M J ref₀ := by
      ext l
      change l∈S.filter (fun l=>label l=t) ↔ l∈C.actualRegularClassLeaves μc S depth M J ref₀
      simp only [FrostmanCube.actualRegularClassLeaves,Finset.mem_filter]
      change (l∈S ∧ label l=t) ↔ (l∈S ∧ label l=label ref₀)
      rw [show label ref₀=t from hlabel t ht]
    have hXeq : X t=actualLiteralRegularClass b o C μ S depth M J ref₀ := hclass t ht
    have hprof := actualLiteralRegularClass_profile b o C μ S depth M J ref₀ hNp h0 hend hJ hmono hstrict hw
      (href t ht) err herrmesh
    dsimp only at hprof
    rw [←hXeq,←hleaves,←hm] at hprof
    obtain ⟨_,_,hαp,hαsupp,hup,hlo,hmodel,hLips⟩ := hprof
    have hbin : ∀ i<J,B i≤d*(depth i-depth (i+1)) := fun i hi=>
      C.actualMeshBranchBin_physical μc S depth M ref₀ i (hmono i)
        (by rw [←h0];exact (antitone_nat_of_succ_le hmono) (Nat.zero_le i))
    have hmodel' := hmodel
    rw [hm] at hmodel'
    have hconst : K*(Real.sqrt d*C.side)^s≤R^κ := by simpa using hN₃ N (by omega)
    have hcenter := actualLiteral_class_centered_growth b o C μ (X t) depth J B hNp hd h0 hend hJ hmono hstrict hbin
      s K err lam κ hK hpos hF hweight hconst hmodel'
    rw [←hm] at hcenter
    exact ⟨hXm,hXsub,hpos,hweight,rfl,hαp,hαsupp,hup,hlo,hLips,hcenter⟩
end
end Falconer
