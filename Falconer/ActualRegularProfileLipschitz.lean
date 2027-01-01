import Falconer.RegularProjectionClassLaw
import Falconer.ActualBModelScalePacket
open Set
namespace Falconer
noncomputable section
/-- The actual piecewise interpolant of descending original mesh
branching labels has a monotone d-Lipschitz slope at every dyadic
integer depth, including crossing mesh boundaries. -/
theorem regularMeshInterpolant_step
    (depth : ℕ→ℕ) (J : ℕ) (b : ℕ→ℕ) (d : ℕ)
    (hdepth : ∀ i,depth (i+1)≤depth i)
    (hstrict : ∀ i<J,depth (i+1)<depth i)
    (hJ : 0<J) (hz : depth J=0)
    (hb : ∀ i<J,b i≤d*(depth i-depth (i+1))) :
    ∀ t<depth 0,0≤regularMeshInterpolant depth J b (t+1)-regularMeshInterpolant depth J b t ∧
      regularMeshInterpolant depth J b (t+1)-regularMeshInterpolant depth J b t≤(d:ℝ) := by
  intro t ht
  have hex : ∃ k,depth k≤t := ⟨J,by rw [hz]; omega⟩
  let k := Nat.find hex
  have hk : k≤J := Nat.find_min' hex (by rw [hz]; omega)
  have hkt : depth k≤t := Nat.find_spec hex
  have hkpos : 0<k := by
    by_contra! hn
    have he : k=0 := by omega
    rw [he] at hkt
    omega
  let i := k-1
  have hi : i<J := by dsimp [i]; omega
  have hik : i+1=k := by dsimp [i]; omega
  have hlow : depth (i+1)≤t := by rwa [hik]
  have hhigh : t+1≤depth i := by
    exact Nat.succ_le_iff.mpr (lt_of_not_ge (Nat.find_min hex (show i<k by dsimp [i]; omega)))
  rw [regularMeshInterpolant_on_interval depth J b hdepth hstrict i t hi hlow (le_trans (Nat.le_succ _) hhigh),
    regularMeshInterpolant_on_interval depth J b hdepth hstrict i (t+1) hi (hlow.trans (Nat.le_succ _)) hhigh]
  have hdiff := regularMeshProfile_diff b J i 1 (by omega)
  simp at hdiff
  rw [hdiff]
  have hxy : ((depth (i+1)):ℝ)<depth i := by exact_mod_cast hstrict i hi
  have hbd : (b i:ℝ)≤(d:ℝ)*((depth i:ℝ)-depth (i+1)) := by
    have hh : (b i:ℝ)≤((d*(depth i-depth (i+1)) : ℕ):ℝ) := by exact_mod_cast hb i hi
    rwa [Nat.cast_mul,Nat.cast_sub (hdepth i)] at hh
  have h := regularMeshLine_slope (depth (i+1):ℝ) (depth i:ℝ) (regularMeshProfile b J (i+1):ℝ)
    (b i:ℝ) d hxy (Nat.cast_nonneg _) hbd (s:=t) (t:=t+1) (by linarith)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Clamp the finite actual model mass profile at the last depth for
global numerical descent lemmas. On all actual depths it is unchanged,
and it is globally monotone with slope bounded by d/N. -/
def actualRegularNormalizedModelProfile (N : ℕ) (depth : ℕ→ℕ) (J : ℕ) (b : ℕ→ℕ) (a : ℕ) : ℝ :=
  regularMeshInterpolant depth J b (min a N)/(N:ℝ)

theorem actualRegularNormalizedModelProfile_lipschitz
    (N d : ℕ) (depth : ℕ→ℕ) (J : ℕ) (b : ℕ→ℕ)
    (hN : 0<N) (h0 : depth 0=N)
    (hdepth : ∀ i,depth (i+1)≤depth i) (hstrict : ∀ i<J,depth (i+1)<depth i)
    (hJ : 0<J) (hz : depth J=0)
    (hb : ∀ i<J,b i≤d*(depth i-depth (i+1))) :
    let m := actualRegularNormalizedModelProfile N depth J b
    m 0=0 ∧ ∀ a c:ℕ,a≤c→0 ≤ m c-m a ∧ m c-m a≤(d:ℝ)/N*((c:ℝ)-a) := by
  dsimp only
  let m := actualRegularNormalizedModelProfile N depth J b
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  have hstep (a:ℕ) : 0 ≤ m (a+1)-m a ∧ m (a+1)-m a≤(d:ℝ)/N := by
    by_cases ha : a<N
    · have hh := regularMeshInterpolant_step depth J b d hdepth hstrict hJ hz hb a (by rwa [h0])
      simp only [m,actualRegularNormalizedModelProfile,Nat.min_eq_left (Nat.succ_le_of_lt ha),
        Nat.min_eq_left ha.le,←sub_div]
      exact ⟨div_nonneg hh.1 hNp.le,div_le_div_of_nonneg_right hh.2 hNp.le⟩
    · have hNa : N≤a := by omega
      simp only [m,actualRegularNormalizedModelProfile,Nat.min_eq_right hNa,
        Nat.min_eq_right (show N≤a+1 by omega),sub_self,le_refl,true_and]
      positivity
  constructor
  · have hi : J-1<J := by omega
    have hj : J-1+1=J := by omega
    have hb0 : depth (J-1+1)≤0 := by rw [hj,hz]
    have he := regularMeshInterpolant_on_interval depth J b hdepth hstrict (J-1) 0 hi hb0 (Nat.zero_le _)
    simp only [m,actualRegularNormalizedModelProfile,Nat.min_eq_left (Nat.zero_le _),he,hj,hz,Nat.cast_zero,
      regularMeshProfile_root,regularMeshLine,sub_self,mul_zero,zero_div,add_zero]
  · intro a c hac
    induction c, hac using Nat.le_induction with
    | base => simp
    | succ c hac ih =>
      obtain ⟨hlo,hhi⟩ := hstep c
      push_cast
      constructor
      · linarith [ih.1,hlo]
      · linarith [ih.2,hhi]

/-- The centered profile of this exact regular class is globally
d/N-Lipschitz, including all depths reached by the literal descent. -/
theorem actualRegularNormalizedCentered_lipschitz
    (N d : ℕ) (depth : ℕ→ℕ) (J : ℕ) (b : ℕ→ℕ)
    (hN : 0<N) (h0 : depth 0=N)
    (hdepth : ∀ i,depth (i+1)≤depth i) (hstrict : ∀ i<J,depth (i+1)<depth i)
    (hJ : 0<J) (hz : depth J=0)
    (hb : ∀ i<J,b i≤d*(depth i-depth (i+1))) :
    let m := actualRegularNormalizedModelProfile N depth J b
    let A := actualDyadicCenteredProfile N d m
    A 0=0 ∧ ∀ a c:ℕ,a≤c→|A c-A a|≤((d:ℝ)/N)*((c:ℝ)-a) := by
  obtain ⟨h0',hm⟩ := actualRegularNormalizedModelProfile_lipschitz N d depth J b hN h0 hdepth hstrict hJ hz hb
  dsimp only
  constructor
  · simp [actualDyadicCenteredProfile,h0']
  · exact discrete_profile_excess_lipschitz _ (by positivity) (by positivity) (by linarith : (d:ℝ)/2≤d) hm
end
end Falconer
