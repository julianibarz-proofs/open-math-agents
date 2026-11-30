import OMAStatements.S_mo_504499
/- References:
MathOverflow question, On a conjecture of A. Shalev, 2025. https://mathoverflow.net/questions/504499
V. A. Kreknin, Solvability of Lie algebras with a regular automorphism of finite period, 1963. https://www.mathnet.ru/eng/dan27970
J. D. Dixon, M. P. F. du Sautoy, A. Mann, and D. Segal, Analytic Pro-p Groups, 2nd ed., 1999, Section 10.5. https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/ddsms.pdf
I. Schur, Über die Kongruenz x^m + y^m ≡ z^m (mod p), 1916. https://mathworld.wolfram.com/SchursTheorem.html
The proof of Schur's theorem adapts the finite-color induction in proofs/wpc-schur-number-6.lean.
-/

-- Problem: On a conjecture of A. Shalev
-- Upstream: formal-conjectures statements/mo-504499.lean:0 (declaration OMA.S_mo_504499.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_504499
open scoped commutatorElement

namespace Shalev

abbrev PS (p : ℕ) := PowerSeries (ZMod p)
abbrev Mat (p n : ℕ) := Matrix (Fin n) (Fin n) (PS p)

theorem mem_cong_iff {p n k : ℕ} (g : SLT p n) :
    g ∈ cong p n k ↔ ∀ i j : Fin n,
      (PowerSeries.X : PS p) ^ k ∣ (g.val - 1 : Mat p n) i j := by
  unfold cong
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg i j
    have he := congrArg (fun a : Matrix.SpecialLinearGroup (Fin n) _ => a.val i j) hg
    change (Ideal.Quotient.mk _) (g.val i j) = _ at he
    rw [Matrix.sub_apply, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    simpa [Matrix.one_apply] using sub_eq_zero.mpr he
  · intro hg
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have he := hg i j
    rw [Matrix.sub_apply, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      sub_eq_zero] at he
    change (Ideal.Quotient.mk _) (g.val i j) = _
    simpa [Matrix.one_apply] using he

theorem cong_antitone (p n : ℕ) : Antitone (cong p n) := by
  intro a b hab g hg
  rw [mem_cong_iff] at hg ⊢
  intro i j
  exact dvd_trans (pow_dvd_pow _ hab) (hg i j)

theorem twisted_injective {G : Type*} [Group G] (φ : MulAut G)
    (hfix : ∀ x, φ x = x → x = 1) :
    Function.Injective (fun x => x⁻¹ * φ x) := by
  intro x y h
  change x⁻¹ * φ x = y⁻¹ * φ y at h
  have hr : x * y⁻¹ = φ (x * y⁻¹) := by
    calc
      x * y⁻¹ = x * (y⁻¹ * φ y) * (φ y)⁻¹ := by group
      _ = x * (x⁻¹ * φ x) * (φ y)⁻¹ := by rw [h]
      _ = φ (x * y⁻¹) := by rw [map_mul, map_inv]; group
  exact div_eq_one.mp (by simpa only [div_eq_mul_inv] using hfix (x * y⁻¹) hr.symm)

theorem twisted_surjective {G : Type*} [Group G] [Finite G] (φ : MulAut G)
    (hfix : ∀ x, φ x = x → x = 1) :
    Function.Surjective (fun x => x⁻¹ * φ x) :=
  Finite.surjective_of_injective (twisted_injective φ hfix)


abbrev MZ (p n : ℕ) := Matrix (Fin n) (Fin n) (ZMod p)

/- The entrywise power-series filtration and its leading coefficient maps. -/
def degreeMem {p n : ℕ} (k : ℕ) (A : Mat p n) : Prop :=
  ∀ i j : Fin n, (PowerSeries.X : PS p) ^ k ∣ A i j

theorem degreeMem_iff_smul {p n k : ℕ} {A : Mat p n} :
    degreeMem k A ↔ ∃ B : Mat p n, A = (PowerSeries.X : PS p) ^ k • B := by
  constructor
  · intro h
    choose B hB using h
    exact ⟨Matrix.of B, Matrix.ext hB⟩
  · rintro ⟨B, rfl⟩ i j
    exact dvd_mul_right _ _

theorem degreeMem_mul {p n a b : ℕ} {A B : Mat p n}
    (hA : degreeMem a A) (hB : degreeMem b B) : degreeMem (a + b) (A * B) := by
  obtain ⟨A, rfl⟩ := degreeMem_iff_smul.mp hA
  obtain ⟨B, rfl⟩ := degreeMem_iff_smul.mp hB
  apply degreeMem_iff_smul.mpr
  exact ⟨A * B, by rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]⟩

theorem degreeMem_all {p n : ℕ} (A : Mat p n) : degreeMem 0 A := by
  intro i j
  simp

theorem degreeMem_add {p n k : ℕ} {A B : Mat p n}
    (hA : degreeMem k A) (hB : degreeMem k B) : degreeMem k (A + B) :=
  fun i j => dvd_add (hA i j) (hB i j)

theorem degreeMem_sub {p n k : ℕ} {A B : Mat p n}
    (hA : degreeMem k A) (hB : degreeMem k B) : degreeMem k (A - B) :=
  fun i j => dvd_sub (hA i j) (hB i j)

theorem degreeMem_mono {p n a b : ℕ} {A : Mat p n}
    (hab : a ≤ b) (hA : degreeMem b A) : degreeMem a A :=
  fun i j => dvd_trans (pow_dvd_pow _ hab) (hA i j)

noncomputable def matCoeff {p n : ℕ} (k : ℕ) (A : Mat p n) : MZ p n :=
  A.map (PowerSeries.coeff k)

theorem matCoeff_of_lt {p n a k : ℕ} {A : Mat p n}
    (hA : degreeMem k A) (h : a < k) : matCoeff a A = 0 :=
  Matrix.ext fun i j => (PowerSeries.X_pow_dvd_iff.mp (hA i j)) a h

theorem degreeMem_next {p n k : ℕ} {A : Mat p n}
    (hA : degreeMem k A) (h : matCoeff k A = 0) : degreeMem (k+1) A := by
  intro i j
  rw [PowerSeries.X_pow_dvd_iff]
  intro a ha
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | halt
  · exact congrFun (congrFun h i) j
  · exact PowerSeries.X_pow_dvd_iff.mp (hA i j) a halt

theorem matCoeff_add {p n : ℕ} (k : ℕ) (A B : Mat p n) :
    matCoeff k (A+B) = matCoeff k A + matCoeff k B :=
  Matrix.ext fun i j => map_add (PowerSeries.coeff k) (A i j) (B i j)

theorem matCoeff_sub {p n : ℕ} (k : ℕ) (A B : Mat p n) :
    matCoeff k (A-B) = matCoeff k A - matCoeff k B :=
  Matrix.ext fun i j => map_sub (PowerSeries.coeff k) (A i j) (B i j)

theorem matCoeff_smul_pow {p n : ℕ} (a k : ℕ) (A : Mat p n) :
    matCoeff (a+k) ((PowerSeries.X : PS p)^k • A) = matCoeff a A :=
  Matrix.ext fun i j => PowerSeries.coeff_X_pow_mul (A i j) k a

theorem matCoeff_zero_mul {p n : ℕ} (A B : Mat p n) :
    matCoeff 0 (A*B) = matCoeff 0 A * matCoeff 0 B := by
  simp only [matCoeff, PowerSeries.coeff_zero_eq_constantCoeff, Matrix.map_mul]

theorem matCoeff_mul {p n a b : ℕ} {A B : Mat p n}
    (hA : degreeMem a A) (hB : degreeMem b B) :
    matCoeff (a+b) (A*B) = matCoeff a A * matCoeff b B := by
  obtain ⟨A, rfl⟩ := degreeMem_iff_smul.mp hA
  obtain ⟨B, rfl⟩ := degreeMem_iff_smul.mp hB
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  simpa only [zero_add] using
    calc
      matCoeff (0+(a+b)) ((PowerSeries.X : PS p)^(a+b) • (A*B)) =
          matCoeff 0 (A*B) := matCoeff_smul_pow _ _ _
      _ = matCoeff 0 A * matCoeff 0 B := matCoeff_zero_mul _ _
      _ = matCoeff (0+a) ((PowerSeries.X : PS p)^a • A) *
          matCoeff (0+b) ((PowerSeries.X : PS p)^b • B) := by
        rw [matCoeff_smul_pow, matCoeff_smul_pow]

theorem mul_sub_one_eq {p n : ℕ} (g h : SLT p n) :
    (g*h).val - (1 : Mat p n) = (g.val - 1) + (h.val - 1) + (g.val-1)*(h.val-1) := by
  change g.val*h.val - 1 = _
  noncomm_ring

theorem commutator_sub_one_eq {p n : ℕ} (g h : SLT p n) :
    (⁅g,h⁆ : SLT p n).val - (1 : Mat p n) =
      ((g.val - 1)*(h.val - 1) - (h.val - 1)*(g.val - 1)) * (g⁻¹ : SLT p n).val *
        (h⁻¹ : SLT p n).val := by
  have hg : g.val * (g⁻¹ : SLT p n).val = 1 := by
    change (g * g⁻¹).val = _
    rw [mul_inv_cancel]
    rfl
  have hh : h.val * (h⁻¹ : SLT p n).val = 1 := by
    change (h * h⁻¹).val = _
    rw [mul_inv_cancel]
    rfl
  rw [commutatorElement_def]
  change g.val*h.val*(g⁻¹ : SLT p n).val*(h⁻¹ : SLT p n).val - 1 = _
  have hab : (g.val - 1)*(h.val - 1) - (h.val - 1)*(g.val - 1) =
      g.val*h.val - h.val*g.val := by noncomm_ring
  rw [hab, sub_mul, sub_mul]
  simp only [mul_assoc, hg, mul_one, hh]

theorem commutator_mem_cong {p n a b : ℕ} (g h : SLT p n)
    (hg : g ∈ cong p n a) (hh : h ∈ cong p n b) : ⁅g,h⁆ ∈ cong p n (a+b) := by
  have hg' := (mem_cong_iff g).mp hg
  have hh' := (mem_cong_iff h).mp hh
  apply (mem_cong_iff _).mpr
  rw [commutator_sub_one_eq]
  have hg₁ := degreeMem_mul hg' hh'
  have hh₁ : degreeMem (a+b) ((h.val-1)*(g.val-1)) := by
    rw [Nat.add_comm]
    exact degreeMem_mul hh' hg'
  have H := degreeMem_mul (degreeMem_sub hg₁ hh₁) (degreeMem_all (g⁻¹ : SLT p n).val)
  change degreeMem (a+b) _
  simpa only [Nat.add_zero] using degreeMem_mul H (degreeMem_all (h⁻¹ : SLT p n).val)

theorem matCoeff_zero_sub_cong {p n a : ℕ} (g : SLT p n)
    (h : g ∈ cong p n a) (ha : 0 < a) : matCoeff 0 g.val = 1 := by
  have h0 := matCoeff_of_lt ((mem_cong_iff g).mp h) ha
  rw [matCoeff_sub, sub_eq_zero] at h0
  rw [h0]
  exact Matrix.map_one _ (map_zero _) (by rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one])

theorem matCoeff_commutator {p n a b : ℕ} (g h : SLT p n)
    (hg : g ∈ cong p n a) (hh : h ∈ cong p n b) (ha : 0 < a) (hb : 0 < b) :
    matCoeff (a+b) ((⁅g,h⁆ : SLT p n).val - 1) =
    matCoeff a (g.val - 1) * matCoeff b (h.val - 1) -
      matCoeff b (h.val - 1) * matCoeff a (g.val - 1) := by
  have hg' := (mem_cong_iff g).mp hg
  have hh' := (mem_cong_iff h).mp hh
  have hg₁ := degreeMem_mul hg' hh'
  have hh₁ : degreeMem (a+b) ((h.val-1)*(g.val-1)) := by
    rw [Nat.add_comm]
    exact degreeMem_mul hh' hg'
  have hsub := degreeMem_sub hg₁ hh₁
  have hi := degreeMem_all (g⁻¹ : SLT p n).val
  have hj := degreeMem_all (h⁻¹ : SLT p n).val
  have hi₀ := matCoeff_zero_sub_cong _ ((cong p n a).inv_mem hg) ha
  have hj₀ := matCoeff_zero_sub_cong _ ((cong p n b).inv_mem hh) hb
  rw [commutator_sub_one_eq]
  conv_lhs => rw [show a+b = (a+b)+0+0 from rfl,
      matCoeff_mul (degreeMem_mul hsub hi) hj, matCoeff_mul hsub hi, hi₀, hj₀, mul_one, mul_one,
      matCoeff_sub, matCoeff_mul hg' hh', Nat.add_comm a b, matCoeff_mul hh' hg']

/- The determinant modulo the next congruence level is linear in the leading matrix coefficient. -/
theorem prod_one_add_nilpotent {R ι : Type*} [CommRing R] (u : R)
    (hu : u * u = 0) (f : ι → R) (s : Finset ι) :
    ∏ i ∈ s, (1 + u * f i) = 1 + u * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    have h : u * f i * (u * ∑ j ∈ s, f j) = 0 := by
      calc
        _ = (u * u) * (f i * ∑ j ∈ s, f j) := by ring
        _ = 0 := by rw [hu, zero_mul]
    linear_combination h

theorem det_one_add_nilpotent_smul {R ι : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] (u : R)
    (hu : u * u = 0) (A : Matrix ι ι R) :
    (1 + u • A).det = 1 + u * A.trace := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Equiv.Perm.one_apply,
      Matrix.one_apply_eq, Equiv.Perm.sign_one, one_smul, Matrix.trace, Matrix.diag] using
        prod_one_add_nilpotent u hu (fun i => A i i) Finset.univ
  · intro σ _ hσ
    have hex : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    obtain ⟨i, hi⟩ := hex
    have hj : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
    let f := fun j => (1 + u • A) (σ j) j
    have hfi : f i = u * A (σ i) i := by simp [f, Matrix.one_apply, hi]
    have hfj : f (σ i) = u * A (σ (σ i)) (σ i) := by simp [f, Matrix.one_apply, hj]
    have hprod : ∏ j, f j = 0 := by
      rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ f (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ (σ i)⟩),
        hfi, hfj]
      calc
        _ = (u*u) * ((∏ j ∈ (Finset.univ.erase i).erase (σ i), f j) *
            A (σ (σ i)) (σ i) * A (σ i) i) := by ring
        _ = 0 := by rw [hu, zero_mul]
    change Equiv.Perm.sign σ • (∏ j, f j) = 0
    rw [hprod, smul_zero]
  · simp

theorem matCoeff_trace_zero {p n : ℕ} (A : Mat p n) :
    (matCoeff 0 A).trace = PowerSeries.constantCoeff A.trace := by
  simp only [Matrix.trace, Matrix.diag, map_sum, matCoeff, PowerSeries.coeff_zero_eq_constantCoeff]
  rfl

theorem quot_det_tangent {p n k : ℕ} (hk : 0 < k) (A : Mat p n) :
    let f := Ideal.Quotient.mk (Ideal.span {((PowerSeries.X : PS p) ^ (k+1))})
    f (1 + (PowerSeries.X : PS p)^k • A).det =
      f (1 + (PowerSeries.X : PS p)^k * A.trace) := by
  dsimp only
  let f := Ideal.Quotient.mk (Ideal.span {((PowerSeries.X : PS p) ^ (k+1))})
  have hnil : f (PowerSeries.X^k) * f (PowerSeries.X^k) = 0 := by
    rw [← map_mul, ← pow_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (by omega)
  change f (1 + (PowerSeries.X : PS p)^k • A).det = f (1 + (PowerSeries.X : PS p)^k * A.trace)
  rw [RingHom.map_det]
  have hM : f.mapMatrix (1 + (PowerSeries.X : PS p)^k • A) =
      1 + f (PowerSeries.X^k) • f.mapMatrix A := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change f ((1 : Mat p n) i j + (PowerSeries.X : PS p)^k * A i j) =
      (1 : Matrix (Fin n) (Fin n) _) i j + f (PowerSeries.X ^ k) * f (A i j)
    simp only [map_add, map_mul, Matrix.one_apply]
    split <;> simp
  rw [hM, det_one_add_nilpotent_smul _ hnil]
  have htr : (f.mapMatrix A).trace = f A.trace := by
    simp only [Matrix.trace, Matrix.diag, map_sum]
    rfl
  rw [htr, map_add, map_one, map_mul]

theorem matCoeff_tangent_trace {p n k : ℕ} (hk : 0 < k)
    (g : SLT p n) (hg : g ∈ cong p n k) :
    (matCoeff k (g.val-1)).trace = 0 := by
  obtain ⟨A, hA⟩ := degreeMem_iff_smul.mp ((mem_cong_iff g).mp hg)
  have hM : g.val = 1 + (PowerSeries.X : PS p)^k • A := by
    rw [← hA]
    abel
  have ht := quot_det_tangent hk A
  dsimp only at ht
  rw [← hM, Matrix.SpecialLinearGroup.det_coe, map_add] at ht
  have ht0 := add_left_cancel (ht.symm.trans (add_zero _).symm)
  have he := PowerSeries.X_pow_dvd_iff.mp
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht0)) (0+k) (by omega)
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff] at he
  rw [hA, show matCoeff k ((PowerSeries.X : PS p)^k • A) = matCoeff 0 A from
    by simpa only [zero_add] using matCoeff_smul_pow 0 k A, matCoeff_trace_zero]
  exact he

theorem matCoeff_tangent_surj {p n k : ℕ} (hk : 0 < k) (hn : 0 < n)
    (B : MZ p n) (hB : B.trace = 0) :
    ∃ g : SLT p n, g ∈ cong p n k ∧ matCoeff k (g.val-1) = B := by
  let A : Mat p n := B.map PowerSeries.C
  have hAB : matCoeff 0 A = B := by
    ext i j
    simpa only [matCoeff, PowerSeries.coeff_zero_eq_constantCoeff, A, Matrix.map_apply] using
      PowerSeries.constantCoeff_C (B i j)
  let M := 1 + (PowerSeries.X : PS p)^k • A
  let f := Ideal.Quotient.mk (Ideal.span {((PowerSeries.X : PS p) ^ (k+1))})
  have hA : (PowerSeries.X : PS p) ∣ A.trace := by
    rw [← pow_one (PowerSeries.X : PS p), PowerSeries.X_pow_dvd_iff]
    intro i hi
    have he : i = 0 := by omega
    rw [he, PowerSeries.coeff_zero_eq_constantCoeff, ← matCoeff_trace_zero, hAB, hB]
  obtain ⟨v,hv⟩ := hA
  have hM : f M.det = 1 := by
    have hd := quot_det_tangent hk A
    change f M.det = f (1 + (PowerSeries.X : PS p)^k * A.trace) at hd
    rw [hd, map_add, map_one, add_eq_left, hv, ← mul_assoc, ← pow_succ,
      map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_mul]
  have hM0 : PowerSeries.constantCoeff M.det = 1 := by
    have hd := Ideal.Quotient.eq.mp (hM.trans (map_one f).symm)
    have h0 := PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hd)
      0 (Nat.zero_lt_succ k)
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, sub_eq_zero] using h0
  obtain ⟨u, hu⟩ : IsUnit M.det :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hM0 ▸ isUnit_one)
  have hui : f ((u⁻¹ : (PS p)ˣ) : PS p) = 1 := by
    have hu1 : f (u : PS p) = 1 := hu ▸ hM
    have hm := congrArg f (show (u : PS p) * ((u⁻¹ : (PS p)ˣ) : PS p) = 1 by simp)
    simpa only [map_mul, map_one, hu1, one_mul] using hm
  let i : Fin n := ⟨0, hn⟩
  let d : Fin n → PS p := fun j => if j = i then ((u⁻¹ : (PS p)ˣ) : PS p) else 1
  let D : Mat p n := Matrix.diagonal d
  have hD : D.det = ((u⁻¹ : (PS p)ˣ) : PS p) := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i]
    · simp [d]
    · intro j _ hj
      simp [d, hj]
    · simp
  have hDM : (D*M).det = 1 := by
    rw [Matrix.det_mul, hD, ← hu]
    simp
  let g : SLT p n := ⟨D*M, hDM⟩
  have hD1 : degreeMem (k+1) (D - 1) := by
    intro a b
    rw [Matrix.sub_apply, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      sub_eq_zero]
    by_cases he : a = b
    · subst b
      by_cases hj : a = i
      · simpa [D, d, hj, f] using hui
      · simp [D, d, hj]
    · simp [D, he]
  have hd : degreeMem (k+1) ((D-1)*M) := by
    simpa only [Nat.add_zero] using degreeMem_mul hD1 (degreeMem_all M)
  have he : g.val - 1 = (D-1)*M + (PowerSeries.X : PS p)^k • A := by
    change D*M-1 = _
    simp only [sub_mul, one_mul, M]
    abel
  have hsm : degreeMem k ((PowerSeries.X : PS p)^k • A) :=
    degreeMem_iff_smul.mpr ⟨A,rfl⟩
  refine ⟨g, (mem_cong_iff g).mpr (he ▸ ?_), ?_⟩
  · exact degreeMem_add (degreeMem_mono (Nat.le_succ k) hd) hsm
  · rw [he, matCoeff_add, matCoeff_of_lt hd (Nat.lt_succ_self k), zero_add]
    simpa only [zero_add] using (matCoeff_smul_pow 0 k A).trans hAB

open Matrix
local instance {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι] :
    LieRing (Matrix ι ι K) := LieRing.ofAssociativeRing

local instance {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι] :
    LieAlgebra K (Matrix ι ι K) := LieAlgebra.ofAssociativeAlgebra

/- Off-diagonal matrix units and diagonal differences are commutators of traceless matrices. -/
theorem traceless_mem_of_brackets {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (e : ι) (h2 : (2 : K) ≠ 0)
    (S : Submodule K (Matrix ι ι K))
    (hb : ∀ X Y : Matrix ι ι K, X.trace = 0 → Y.trace = 0 → X*Y-Y*X ∈ S)
    (B : Matrix ι ι K) (hB : B.trace = 0) : B ∈ S := by
  classical
  have hd (i j : ι) (a : K) : single i i a - single j j a ∈ S := by
    by_cases h : i = j
    · subst j
      simp
    · simpa only [single_mul_single_same, mul_one, one_mul] using
        hb (single i j a) (single j i 1) (trace_single_eq_of_ne _ _ _ h)
          (trace_single_eq_of_ne _ _ _ (Ne.symm h))
  have ho (i j : ι) (a : K) (h : i ≠ j) : single i j a ∈ S := by
    let D : Matrix ι ι K := single i i 1 - single j j 1
    let E : Matrix ι ι K := single i j (a/2)
    have hD : D.trace = 0 := by simp [D, trace_sub, trace_single_eq_same]
    have hE : E.trace = 0 := trace_single_eq_of_ne _ _ _ h
    have H := hb D E hD hE
    change (single i i (1:K) - single j j 1) * single i j (a/2) -
      single i j (a/2) * (single i i 1 - single j j 1) ∈ S at H
    rw [sub_mul, mul_sub, single_mul_single_same, single_mul_single_of_ne 1 j j i (Ne.symm h) (a/2),
      single_mul_single_of_ne (a/2) i j i (Ne.symm h) 1, single_mul_single_same, one_mul, mul_one, sub_zero,
      zero_sub, sub_neg_eq_add, ← single_add] at H
    have hs : a/2 + a/2 = a := by field_simp; ring
    rwa [hs] at H
  let O := fun i j => if i = j then (0 : Matrix ι ι K) else single i j (B i j)
  let D := fun i => single i i (B i i) - single e e (B i i)
  have hO : (∑ i, ∑ j, O i j) ∈ S := by
    apply sum_mem
    intro i _
    apply sum_mem
    intro j _
    by_cases h : i = j
    · simp [O, h]
    · simpa [O, h] using ho i j (B i j) h
  have hD : (∑ i, D i) ∈ S := sum_mem fun i _ => hd i e (B i i)
  have hDeq : (∑ i, D i) = ∑ i, single i i (B i i) := by
    rw [show (∑ i, D i) = ∑ i, (single i i (B i i) - single e e (B i i)) from rfl,
      Finset.sum_sub_distrib]
    change _ - (∑ i, (singleAddMonoidHom e e) (B i i)) = _
    rw [← map_sum]
    change _ - single e e B.trace = _
    rw [hB, single_zero, sub_zero]
  have hdecomp (i : ι) :
      (∑ j, O i j) + single i i (B i i) = ∑ j, single i j (B i j) := by
    let T := fun j => if i = j then single i j (B i j) else (0 : Matrix ι ι K)
    have hT : (∑ j, T j) = single i i (B i i) := by
      rw [Finset.sum_eq_single i]
      · simp [T]
      · intro j _ hj
        simp [T, hj.symm]
      · simp
    rw [← hT, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [T, O, hij]
  have hsum : (∑ i, ∑ j, O i j) + (∑ i, D i) = B := by
    rw [hDeq, ← Finset.sum_add_distrib]
    simp_rw [hdecomp]
    exact (matrix_eq_sum_single B).symm
  rw [← hsum]
  exact S.add_mem hO hD

def traceless (K ι : Type*) [CommRing K] [Fintype ι] [DecidableEq ι] :
    LieSubalgebra K (Matrix ι ι K) :=
  { (traceLinearMap ι K K).ker with
    lie_mem' := by
      intro X Y _ _
      change trace (X * Y - Y * X) = 0
      rw [trace_sub, trace_mul_comm X Y, sub_self] }

theorem perfect_traceless {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (e : ι) (h2 : (2 : K) ≠ 0) :
    Submodule.span K {z : traceless K ι | ∃ x y : traceless K ι, ⁅x,y⁆ = z} = ⊤ := by
  let A := traceless K ι
  let S := Submodule.span K {z : A | ∃ x y : A, ⁅x,y⁆ = z}
  let W := S.map A.toSubmodule.subtype
  apply top_unique
  intro B _
  have hWB : (B : Matrix ι ι K) ∈ W := by
    apply traceless_mem_of_brackets e h2 W _ _ B.property
    intro X Y hX hY
    let x : A := ⟨X, hX⟩
    let y : A := ⟨Y, hY⟩
    exact ⟨⁅x,y⁆, Submodule.subset_span ⟨x,y,rfl⟩, rfl⟩
  obtain ⟨a, ha, he⟩ := hWB
  exact (Subtype.ext he : a = B) ▸ ha

open scoped commutatorElement

noncomputable abbrev C (p n a : ℕ) : Subgroup (cong p n 1) :=
  (cong p n a).subgroupOf (cong p n 1)

theorem C_antitone (p n : ℕ) : Antitone (C p n) :=
  fun _ _ h _ hx => cong_antitone p n h hx

theorem C_one (p n : ℕ) : C p n 1 = ⊤ := by
  ext x
  exact iff_of_true x.property trivial

theorem lead_mul {p n a : ℕ} (ha : 0 < a) (g h : SLT p n)
    (hg : g ∈ cong p n a) (hh : h ∈ cong p n a) :
    matCoeff a ((g*h).val-1) = matCoeff a (g.val-1) + matCoeff a (h.val-1) := by
  rw [mul_sub_one_eq, matCoeff_add, matCoeff_add,
    matCoeff_of_lt (degreeMem_mul ((mem_cong_iff g).mp hg) ((mem_cong_iff h).mp hh))
      (by omega), add_zero]

noncomputable def lead {p n a : ℕ} (ha : 0 < a) :
    C p n a →* Multiplicative (traceless (ZMod p) (Fin n)) where
  toFun g := Multiplicative.ofAdd ⟨matCoeff a (g.val.val.val-1),
    matCoeff_tangent_trace ha g.val.val g.property⟩
  map_one' := by
    change Multiplicative.ofAdd (⟨matCoeff a ((1 : Mat p n)-1), _⟩ :
      traceless (ZMod p) (Fin n)) = Multiplicative.ofAdd 0
    congr 1
    apply Subtype.ext
    change matCoeff a ((1 : Mat p n)-1) = 0
    rw [sub_self]
    exact Matrix.ext fun _ _ => map_zero (PowerSeries.coeff a)
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    exact lead_mul ha g.val.val h.val.val g.property h.property

theorem lead_surjective {p n a : ℕ} (ha : 0 < a) (hn : 0 < n) :
    Function.Surjective (lead (p := p) (n := n) ha) := by
  intro B
  obtain ⟨g, hg, he⟩ := matCoeff_tangent_surj ha hn B.toAdd.val B.toAdd.property
  exact ⟨⟨⟨g, cong_antitone p n ha hg⟩, hg⟩, congrArg Multiplicative.ofAdd (Subtype.ext he)⟩

theorem lead_ker {p n a : ℕ} (ha : 0 < a) (g : C p n a) :
    lead ha g = 1 ↔ g.val ∈ C p n (a+1) := by
  constructor
  · intro hg
    have hz := congrArg (fun B : Multiplicative (traceless (ZMod p) (Fin n)) => B.toAdd.val) hg
    exact (mem_cong_iff g.val.val).mpr
      (degreeMem_next ((mem_cong_iff g.val.val).mp g.property) hz)
  · intro hg
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    exact matCoeff_of_lt ((mem_cong_iff g.val.val).mp hg) (Nat.lt_succ_self a)

theorem C_comm_le {p n a b : ℕ} :
    ⁅C p n a, C p n b⁆ ≤ C p n (a+b) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  exact commutator_mem_cong g.val h.val hg hh

theorem C_le_comm_sup {p n a b : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) :
    C p n (a+b) ≤ ⁅C p n a,C p n b⁆ ⊔ C p n (a+b+1) := by
  classical
  let H := ⁅C p n a,C p n b⁆
  let J : Subgroup (Multiplicative (traceless (ZMod p) (Fin n))) :=
    (H.subgroupOf (C p n (a+b))).map (lead (by omega : 0 < a+b))
  let V : AddSubgroup (traceless (ZMod p) (Fin n)) :=
    { carrier := {x | Multiplicative.ofAdd x ∈ J}
      zero_mem' := J.one_mem
      add_mem' := fun hx hy => J.mul_mem hx hy
      neg_mem' := fun hx => J.inv_mem hx }
  let S := AddSubgroup.toZModSubmodule p V
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hspan := perfect_traceless (K := ZMod p) (⟨0, hn⟩ : Fin n) h2
  have hS : S = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨A,B,rfl⟩
    obtain ⟨g,hg⟩ := lead_surjective ha hn (Multiplicative.ofAdd A)
    obtain ⟨h,hh⟩ := lead_surjective hb hn (Multiplicative.ofAdd B)
    have hcomm : ⁅g.val,h.val⁆ ∈ H :=
      Subgroup.commutator_mem_commutator g.property h.property
    change Multiplicative.ofAdd ⁅A,B⁆ ∈
      Subgroup.map (lead _) (H.subgroupOf (C p n (a+b)))
    apply Subgroup.mem_map.mpr
    refine ⟨⟨⁅g.val,h.val⁆, C_comm_le hcomm⟩, hcomm, ?_⟩
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    have hA := congrArg (fun x : Multiplicative (traceless (ZMod p) (Fin n)) => x.toAdd.val) hg
    have hB := congrArg (fun x : Multiplicative (traceless (ZMod p) (Fin n)) => x.toAdd.val) hh
    change matCoeff a (g.val.val.val - 1) = A.val at hA
    change matCoeff b (h.val.val.val - 1) = B.val at hB
    change matCoeff (a+b) ((⁅g.val.val,h.val.val⁆ : SLT p n).val - 1) =
      A.val * B.val - B.val * A.val
    exact (matCoeff_commutator g.val.val h.val.val g.property h.property ha hb).trans
      (by rw [hA,hB])
  intro g hg
  let u : C p n (a+b) := ⟨g,hg⟩
  have hu : (lead (by omega : 0 < a+b) u).toAdd ∈ S := hS ▸ Submodule.mem_top
  change lead (by omega : 0 < a+b) u ∈
    Subgroup.map (lead _) (H.subgroupOf (C p n (a+b))) at hu
  obtain ⟨v, hv, he⟩ := Subgroup.mem_map.mp hu
  have h1 : lead (by omega : 0 < a+b) (u * v⁻¹) = 1 := by
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have hw : g * v.val⁻¹ ∈ C p n (a+b+1) := (lead_ker (by omega) _).mp h1
  have hgv : g = (g*v.val⁻¹)*v.val := by group
  rw [hgv]
  exact (H ⊔ C p n (a+b+1)).mul_mem
    ((le_sup_right : C p n (a+b+1) ≤ H ⊔ C p n (a+b+1)) hw)
    ((le_sup_left : H ≤ H ⊔ C p n (a+b+1)) hv)

/- The commutator subgroup surjects onto the next congruence layer. Descending from the zero layer gives the full commutator equality. -/
theorem commutator_map_C_eq {p n k : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (N : Subgroup (cong p n 1)) [N.Normal] (hN : C p n k ≤ N)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ⁅(C p n a).map (QuotientGroup.mk' N), (C p n b).map (QuotientGroup.mk' N)⁆ =
      (C p n (a+b)).map (QuotientGroup.mk' N) := by
  let f := QuotientGroup.mk' N
  let D (d : ℕ) := (C p n d).map f
  have hD : Antitone D := fun _ _ h => Subgroup.map_mono (C_antitone p n h)
  have hbot : D k = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro x ⟨g,hg,rfl⟩
    exact (QuotientGroup.eq_one_iff g).mpr (hN hg)
  have hcomm (i j : ℕ) : ⁅D i,D j⁆ ≤ D (i+j) := by
    change ⁅(C p n i).map f,(C p n j).map f⁆ ≤ (C p n (i+j)).map f
    rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono C_comm_le
  have hstep (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
      D (i+j) ≤ ⁅D i,D j⁆ ⊔ D (i+j+1) := by
    change (C p n (i+j)).map f ≤ _ ⊔ (C p n (i+j+1)).map f
    rw [show ⁅D i,D j⁆ = (⁅C p n i,C p n j⁆).map f from
      (Subgroup.map_commutator _ _ _).symm, ← Subgroup.map_sup]
    exact Subgroup.map_mono (C_le_comm_sup hp hn hi hj)
  apply le_antisymm (hcomm a b)
  have hback (r t : ℕ) (ht : k ≤ a+t+b+r) : D (a+t+b) ≤ ⁅D a,D b⁆ := by
    induction r generalizing t with
    | zero =>
      exact (hD (by omega : k ≤ a+t+b)).trans (hbot ▸ bot_le)
    | succ r ih =>
      have hnext := ih (t+1) (by omega)
      apply (hstep (a+t) b (by omega) hb).trans
      apply sup_le
      · exact Subgroup.commutator_mono (hD (by omega : a ≤ a+t)) le_rfl
      · rwa [show a+t+b+1 = a+(t+1)+b by omega]
  simpa using hback k 0 (by omega)


noncomputable def truncCoeffs (p k : ℕ) :
    (PS p ⧸ Ideal.span {(PowerSeries.X : PS p) ^ k}) → Fin k → ZMod p :=
  fun z i => Quotient.liftOn' z (PowerSeries.coeff i.val)
    (by
      intro a b h
      have hm : a-b ∈ Ideal.span {(PowerSeries.X : PS p) ^ k} :=
        (Ideal.Quotient.eq).mp (Quotient.sound h)
      have hd := Ideal.mem_span_singleton.mp hm
      have hz := PowerSeries.X_pow_dvd_iff.mp hd i.val i.isLt
      simpa only [map_sub, sub_eq_zero] using hz)

theorem truncCoeffs_injective (p k : ℕ) : Function.Injective (truncCoeffs p k) := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro i hi
  have hc := congrFun h (⟨i, hi⟩ : Fin k)
  change PowerSeries.coeff i a = PowerSeries.coeff i b at hc
  rw [map_sub, sub_eq_zero]
  exact hc

theorem finite_target {p n k : ℕ} [NeZero p] :
    Finite (Matrix.SpecialLinearGroup (Fin n)
      (PS p ⧸ Ideal.span {(PowerSeries.X : PS p) ^ k})) := by
  letI := Finite.of_injective (truncCoeffs p k) (truncCoeffs_injective p k)
  exact Finite.of_injective Subtype.val (fun a b h => Subtype.ext h)

theorem finite_contQuotient {p n k : ℕ} [NeZero p]
    (N : Subgroup (cong p n 1)) [N.Normal]
    (hN : (cong p n k).subgroupOf (cong p n 1) ≤ N) : Finite (cong p n 1 ⧸ N) := by
  let f := (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk
    (Ideal.span {(PowerSeries.X : PS p) ^ k}))).comp (cong p n 1).subtype
  have hf : f.ker = (cong p n k).subgroupOf (cong p n 1) := rfl
  letI := finite_target (p := p) (n := n) (k := k)
  haveI : Finite ((cong p n 1) ⧸ f.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
  let g := QuotientGroup.map f.ker N (MonoidHom.id _) (hf ▸ hN)
  apply Finite.of_surjective g
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
  exact ⟨QuotientGroup.mk' f.ker y, QuotientGroup.map_mk' _ _ _ _ _⟩

section Layers

open scoped commutatorElement

variable {p n : ℕ}
variable (N : Subgroup (cong p n 1)) [N.Normal]

noncomputable abbrev D (a : ℕ) : Subgroup (cong p n 1 ⧸ N) :=
  (C p n a).map (QuotientGroup.mk' N)

local instance (a : ℕ) : (C p n a).Normal := by
  change ((Matrix.SpecialLinearGroup.map
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PS p)^a}))).comp
      (cong p n 1).subtype).ker.Normal
  infer_instance

instance dNormal (a : ℕ) : (D N a).Normal :=
  (inferInstance : (C p n a).Normal).map _ (QuotientGroup.mk'_surjective N)

theorem D_antitone : Antitone (D N) :=
  fun _ _ h => Subgroup.map_mono (C_antitone p n h)

theorem D_one : D N 1 = ⊤ := by
  unfold D
  rw [C_one, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

theorem D_bot {k : ℕ} (hN : C p n k ≤ N) : D N k = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  rintro x ⟨g,hg,rfl⟩
  exact (QuotientGroup.eq_one_iff g).mpr (hN hg)

theorem D_comm_le (a b : ℕ) : ⁅D N a,D N b⁆ ≤ D N (a+b) := by
  unfold D
  rw [← Subgroup.map_commutator]
  exact Subgroup.map_mono C_comm_le

theorem D_comm_eq [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    {k : ℕ} (hN : C p n k ≤ N) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ⁅D N a,D N b⁆ = D N (a+b) :=
  commutator_map_C_eq hp hn N hN ha hb

theorem D_lower_central [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    {k : ℕ} (hN : C p n k ≤ N) (a : ℕ) :
    D N (a+1) = Subgroup.lowerCentralSeries (⊤ : Subgroup (cong p n 1 ⧸ N)) a := by
  induction a with
  | zero => simpa only [zero_add, Subgroup.lowerCentralSeries_zero] using D_one N
  | succ a ih =>
    rw [Subgroup.lowerCentralSeries_succ, ← ih, ← D_one N,
      D_comm_eq N hp hn hN (Nat.succ_pos a) Nat.one_pos]

theorem D_char [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    {k : ℕ} (hN : C p n k ≤ N) (a : ℕ) (ha : 0 < a) : (D N a).Characteristic := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [D_lower_central N hp hn hN j]
  infer_instance

theorem derived_le_D (a : ℕ) :
    derivedSeries (cong p n 1 ⧸ N) a ≤ D N (a+1) := by
  induction a with
  | zero => rw [derivedSeries_zero, zero_add, D_one]
  | succ a ih =>
    rw [derivedSeries_succ]
    have ht : derivedSeries (cong p n 1 ⧸ N) a ≤ D N 1 := by
      rw [D_one]
      exact le_top
    exact (Subgroup.commutator_mono ih ht).trans (D_comm_le N (a+1) 1)

theorem D_bot_of_eq_succ [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    {k : ℕ} (hN : C p n k ≤ N) (a : ℕ) (ha : 0 < a)
    (h : D N a = D N (a+1)) : D N a = ⊥ := by
  have eqs (j : ℕ) : D N (a+j) = D N (a+j+1) := by
    induction j with
    | zero => simpa only [add_zero] using h
    | succ j ih =>
      change D N (a+j+1) = D N (a+j+1+1)
      calc
        D N (a+j+1) = ⁅D N (a+j), D N 1⁆ :=
          (D_comm_eq N hp hn hN (by omega : 0 < a+j) Nat.one_pos).symm
        _ = ⁅D N (a+j+1), D N 1⁆ := congrArg (fun u => ⁅u,D N 1⁆) ih
        _ = D N (a+j+1+1) := D_comm_eq N hp hn hN (by omega) Nat.one_pos
  have hconst (j : ℕ) : D N a = D N (a+j) := by
    induction j with
    | zero => rw [add_zero]
    | succ j ih => exact ih.trans (eqs j)
  exact (hconst k).trans (bot_unique ((D_antitone N (by omega : k ≤ a+k)).trans
    (le_of_eq (D_bot N hN))))

/- Map a leading matrix coefficient into the corresponding quotient layer by choosing a lift. -/
noncomputable def layerProj {a : ℕ} (ha : 0 < a) (hn : 0 < n) :
    Multiplicative (traceless (ZMod p) (Fin n)) →* ((cong p n 1 ⧸ N) ⧸ D N (a+1)) := by
  classical
  let f : C p n a →* ((cong p n 1 ⧸ N) ⧸ D N (a+1)) :=
    (QuotientGroup.mk' _).comp ((QuotientGroup.mk' N).comp (C p n a).subtype)
  have hf : ∀ g h, lead ha g = lead ha h → f g = f h := by
    intro g h he
    have hk : lead ha (g⁻¹*h) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have hmem := (lead_ker ha _).mp hk
    have he1 : f (g⁻¹*h) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Subgroup.mem_map.mpr ⟨(g⁻¹*h).val, hmem, rfl⟩
    rw [map_mul, map_inv, inv_mul_eq_one] at he1
    exact he1
  let s := Function.surjInv (lead_surjective (p := p) ha hn)
  have hs := Function.rightInverse_surjInv (lead_surjective (p := p) ha hn)
  refine { toFun := fun x => f (s x), map_one' := ?_, map_mul' := ?_ }
  · rw [hf (s 1) 1 (by rw [hs 1, map_one]), map_one]
  · intro x y
    rw [← map_mul]
    exact hf (s (x*y)) (s x*s y) (by rw [hs (x*y), map_mul, hs x, hs y])

theorem layerProj_apply_lead {a : ℕ} (ha : 0 < a) (hn : 0 < n) (g : C p n a) :
    layerProj N ha hn (lead ha g) =
      QuotientGroup.mk' (D N (a+1)) (QuotientGroup.mk' N g.val) := by
  classical
  unfold layerProj
  let s := Function.surjInv (lead_surjective (p := p) ha hn)
  have he : lead ha (s (lead ha g)) = lead ha g :=
    Function.rightInverse_surjInv (lead_surjective (p := p) ha hn) _
  have hk : lead ha ((s (lead ha g))⁻¹*g) = 1 := by
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hmem := (lead_ker ha _).mp hk
  change QuotientGroup.mk' (D N (a+1)) (QuotientGroup.mk' N (s (lead ha g)).val) =
    QuotientGroup.mk' (D N (a+1)) (QuotientGroup.mk' N g.val)
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  exact Subgroup.mem_map.mpr ⟨((s (lead ha g))⁻¹*g).val, hmem, rfl⟩

theorem lead_commutator {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (g : C p n a) (h : C p n b) :
    lead (by omega : 0 < a+b)
      (⟨⁅g.val,h.val⁆, C_comm_le (Subgroup.commutator_mem_commutator g.property h.property)⟩ :
        C p n (a+b)) =
    Multiplicative.ofAdd ⁅(lead ha g).toAdd, (lead hb h).toAdd⁆ := by
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact matCoeff_commutator g.val.val h.val.val g.property h.property ha hb

end Layers

open scoped commutatorElement

section GroupAux

variable {G : Type*} [Group G]

theorem quotient_fixed_free [Finite G] (K : Subgroup G) [K.Normal]
    (φ : MulAut G) (ψ : MulAut (G ⧸ K))
    (hmap : ∀ x, ψ (QuotientGroup.mk' K x) = QuotientGroup.mk' K (φ x))
    (hf : ∀ x, φ x = x → x = 1) :
    ∀ x, ψ x = x → x = 1 := by
  let q := QuotientGroup.mk' K
  let f (x : G ⧸ K) := x⁻¹ * ψ x
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨a,ha⟩ := twisted_surjective φ hf x
    change a⁻¹ * φ a = x at ha
    exact ⟨q a, by
      change (q a)⁻¹ * ψ (q a) = q x
      rw [hmap, ← map_inv, ← map_mul, ha]⟩
  letI : Finite (G ⧸ K) := Finite.of_surjective q (QuotientGroup.mk'_surjective K)
  have hi := Finite.injective_iff_surjective.mpr hsurj
  intro x hx
  apply hi
  simp [f, hx]

theorem commutator_quot_congr (K : Subgroup G) [K.Normal]
    (A B I J : Subgroup G) (hI : ⁅I,B⁆ ≤ K) (hJ : ⁅A,J⁆ ≤ K)
    (x x' y y' : G) (hx' : x' ∈ A) (hy : y ∈ B)
    (hdx : x⁻¹*x' ∈ I) (hdy : y⁻¹*y' ∈ J) :
    QuotientGroup.mk' K ⁅x,y⁆ = QuotientGroup.mk' K ⁅x',y'⁆ := by
  let q := QuotientGroup.mk' K
  let u := x⁻¹*x'
  let v := y⁻¹*y'
  have he1 : x' = x*u := by dsimp [u]; group
  have he2 : y' = y*v := by dsimp [v]; group
  have hk1 : ⁅q u,q y⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (hI (Subgroup.commutator_mem_commutator hdx hy))
  have hk2 : ⁅q x',q v⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (hJ (Subgroup.commutator_mem_commutator hx' hdy))
  change q ⁅x,y⁆ = q ⁅x',y'⁆
  simp only [map_commutatorElement]
  calc
    ⁅q x,q y⁆ = ⁅q x',q y⁆ := by
      rw [he1, map_mul, commutatorElement_mul_left_eq_conj_mul, hk1, mul_one,
        mul_inv_cancel, one_mul]
    _ = ⁅q x',q y'⁆ := by
      rw [he2, map_mul, commutatorElement_mul_right_eq_mul_conj, hk2, mul_one]
      group

end GroupAux

section ActionLayer

open scoped commutatorElement

variable {p n k : ℕ} [Fact p.Prime]
variable (N : Subgroup (cong p n 1)) [N.Normal]
variable (hp : 3 ≤ p) (hn : 0 < n) (hN : C p n k ≤ N)
variable (φ : MulAut (cong p n 1 ⧸ N))

noncomputable def induced {a : ℕ} (ha : 0 < a) : MulAut ((cong p n 1 ⧸ N) ⧸ D N (a+1)) :=
  QuotientGroup.congr _ _ φ ((Subgroup.characteristic_iff_map_eq.mp
    (D_char N hp hn hN (a+1) (by omega))) φ)

theorem induced_mk {a : ℕ} (ha : 0 < a) (x : cong p n 1 ⧸ N) :
    induced N hp hn hN φ ha (QuotientGroup.mk' (D N (a+1)) x) =
      QuotientGroup.mk' (D N (a+1)) (φ x) := rfl

theorem induced_fixed_free {a : ℕ} (ha : 0 < a)
    (hfix : ∀ x, φ x = x → x = 1) : ∀ x,
      induced N hp hn hN φ ha x = x → x = 1 := by
  haveI := finite_contQuotient N hN
  exact quotient_fixed_free _ φ _ (induced_mk N hp hn hN φ ha) hfix

theorem induced_preserves_layer {a : ℕ} (ha : 0 < a)
    (x : traceless (ZMod p) (Fin n)) :
    ∃ y : traceless (ZMod p) (Fin n),
      induced N hp hn hN φ ha (layerProj N ha hn (Multiplicative.ofAdd x)) =
        layerProj N ha hn (Multiplicative.ofAdd y) := by
  obtain ⟨g,hg⟩ := lead_surjective ha hn (Multiplicative.ofAdd x)
  have hmem : QuotientGroup.mk' N g.val ∈ D N a := ⟨g.val,g.property,rfl⟩
  have hφmem : φ (QuotientGroup.mk' N g.val) ∈ D N a := by
    have hc := (Subgroup.characteristic_iff_comap_eq.mp (D_char N hp hn hN a ha)) φ
    change QuotientGroup.mk' N g.val ∈ Subgroup.comap φ.toMonoidHom (D N a)
    rwa [hc]
  obtain ⟨g',hg',he⟩ := Subgroup.mem_map.mp hφmem
  let w : C p n a := ⟨g',hg'⟩
  refine ⟨(lead ha w).toAdd, ?_⟩
  rw [← hg, layerProj_apply_lead, induced_mk, show
    Multiplicative.ofAdd (lead ha w).toAdd = lead ha w from rfl, layerProj_apply_lead]
  exact congrArg (QuotientGroup.mk' (D N (a+1))) he.symm

theorem induced_layer_bracket {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x y u v : traceless (ZMod p) (Fin n))
    (hx : induced N hp hn hN φ ha (layerProj N ha hn (Multiplicative.ofAdd x)) =
      layerProj N ha hn (Multiplicative.ofAdd u))
    (hy : induced N hp hn hN φ hb (layerProj N hb hn (Multiplicative.ofAdd y)) =
      layerProj N hb hn (Multiplicative.ofAdd v)) :
    induced N hp hn hN φ (by omega : 0 < a+b)
      (layerProj N (by omega : 0 < a+b) hn (Multiplicative.ofAdd ⁅x,y⁆)) =
    layerProj N (by omega : 0 < a+b) hn (Multiplicative.ofAdd ⁅u,v⁆) := by
  obtain ⟨gx,hgx⟩ := lead_surjective ha hn (Multiplicative.ofAdd x)
  obtain ⟨gy,hgy⟩ := lead_surjective hb hn (Multiplicative.ofAdd y)
  obtain ⟨gu,hgu⟩ := lead_surjective ha hn (Multiplicative.ofAdd u)
  obtain ⟨gv,hgv⟩ := lead_surjective hb hn (Multiplicative.ofAdd v)
  change (lead ha gx).toAdd = x at hgx
  change (lead hb gy).toAdd = y at hgy
  change (lead ha gu).toAdd = u at hgu
  change (lead hb gv).toAdd = v at hgv
  subst x y u v
  change induced N hp hn hN φ ha (layerProj N ha hn (lead ha gx)) =
    layerProj N ha hn (lead ha gu) at hx
  change induced N hp hn hN φ hb (layerProj N hb hn (lead hb gy)) =
    layerProj N hb hn (lead hb gv) at hy
  rw [layerProj_apply_lead, induced_mk, layerProj_apply_lead] at hx hy
  rw [← lead_commutator ha hb gx gy, ← lead_commutator ha hb gu gv,
    layerProj_apply_lead, induced_mk, layerProj_apply_lead,
    map_commutatorElement, map_commutatorElement φ, map_commutatorElement]
  have h1 : ⁅D N (a+1),D N b⁆ ≤ D N (a+b+1) := by
    simpa only [Nat.add_right_comm a 1 b] using D_comm_le N (a+1) b
  have h2 : ⁅D N a,D N (b+1)⁆ ≤ D N (a+b+1) := by
    simpa only [← Nat.add_assoc] using D_comm_le N a (b+1)
  exact commutator_quot_congr _ _ _ _ _ h1 h2 _ _ _ _
    ⟨gu.val,gu.property,rfl⟩ (by
      have hc := (Subgroup.characteristic_iff_comap_eq.mp (D_char N hp hn hN b hb)) φ
      change QuotientGroup.mk' N gy.val ∈ Subgroup.comap φ.toMonoidHom (D N b)
      rw [hc]
      exact ⟨gy.val,gy.property,rfl⟩)
    (QuotientGroup.eq.mp hx) (QuotientGroup.eq.mp hy)

noncomputable def layerGraph (a : ℕ) :
    Set (traceless (ZMod p) (Fin n) × traceless (ZMod p) (Fin n)) :=
  if ha : 0 < a then
    {w | induced N hp hn hN φ ha (layerProj N ha hn (Multiplicative.ofAdd w.1)) =
      layerProj N ha hn (Multiplicative.ofAdd w.2)}
  else ∅

theorem mem_layerGraph {a : ℕ} (ha : 0 < a) (x y : traceless (ZMod p) (Fin n)) :
    (x,y) ∈ layerGraph N hp hn hN φ a ↔
      induced N hp hn hN φ ha (layerProj N ha hn (Multiplicative.ofAdd x)) =
        layerProj N ha hn (Multiplicative.ofAdd y) := by
  simp [layerGraph, ha]

theorem D_eq_next_of_proj_trivial {a : ℕ} (ha : 0 < a)
    (h : ∀ x, layerProj N ha hn x = 1) :
    D N a = D N (a+1) := by
  apply le_antisymm _ (D_antitone N (Nat.le_succ a))
  rintro x ⟨g,hg,rfl⟩
  have he := h (lead ha ⟨g,hg⟩)
  rw [layerProj_apply_lead] at he
  exact (QuotientGroup.eq_one_iff _).mp he

end ActionLayer

section GradedPerfect

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable {q : ℕ} [NeZero q]

theorem grade_sum_gt {i j s : Fin q} (hi : s < i) (hj : j ≠ 0)
    (hij : j + i = s) : s < j := by
  have him : i.val < q := i.isLt
  have hjm : j.val < q := j.isLt
  have hz : j.val ≠ 0 := by
    intro h
    apply hj
    exact Fin.ext (by simpa using h)
  have hs : s.val < i.val := hi
  have h := congrArg Fin.val hij
  change (j.val + i.val) % q = s.val at h
  by_cases hq : j.val + i.val < q
  · rw [Nat.mod_eq_of_lt hq] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    change s.val < j.val
    omega

/- Kreknin induction removes the grades one at a time. Jacobi lets the last entry of a bracket be chosen from the remaining generating grades. -/
theorem no_perfect_grading
    (E : Fin q → Submodule K L)
    (pr : Fin q → L →ₗ[K] L)
    (hproj : ∀ i j x, x ∈ E j → pr i x = if i = j then x else 0)
    (hz : E 0 = ⊥)
    (hbr : ∀ i j x y, x ∈ E i → y ∈ E j → ⁅x,y⁆ ∈ E (i+j))
    (hspan : Submodule.span K {x : L | ∃ i, x ∈ E i} = ⊤)
    (hperfect : Submodule.span K {z : L | ∃ x y : L, ⁅x,y⁆ = z} = ⊤) :
    ∀ x : L, x = 0 := by
  let gen (s : ℕ) := {x : L | ∃ i : Fin q, s ≤ i.val ∧ x ∈ E i}
  let H (s : ℕ) := LieSubalgebra.lieSpan K L (gen s)
  have hbase : H 0 = ⊤ := by
    apply LieSubalgebra.toSubmodule_injective
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi⟩
    exact LieSubalgebra.subset_lieSpan ⟨i, Nat.zero_le _, hi⟩
  have hstep (s : Fin q) (htop : H s.val = ⊤) : H (s.val + 1) = ⊤ := by
    let J := H (s.val + 1)
    let good := {y : L | ∃ i, y ∈ E i ∧
      ∀ j (x : L), x ∈ E j → j + i = s → ⁅x,y⁆ ∈ J}
    have hgbr {x y : L} (hx : x ∈ good) (hy : y ∈ good) :
        ⁅x,y⁆ ∈ good := by
      obtain ⟨i, hi, hix⟩ := hx
      obtain ⟨j, hj, hjy⟩ := hy
      refine ⟨i+j, hbr _ _ _ _ hi hj, ?_⟩
      intro k z hk he
      rw [leibniz_lie]
      apply J.add_mem
      · exact hjy (k+i) _ (hbr _ _ _ _ hk hi) (by simpa only [add_assoc] using he)
      · rw [← lie_skew x ⁅z,y⁆]
        exact J.toSubmodule.neg_mem
          (hix (k+j) _ (hbr _ _ _ _ hk hj) (by simpa only [add_assoc, add_comm j i] using he))
    let A : LieSubalgebra K L :=
      { Submodule.span K good with
        lie_mem' := by
          intro x y hx hy
          refine Submodule.span_induction₂ (p := fun a b _ _ => ⁅a,b⁆ ∈ Submodule.span K good)
            (fun a b ha hb => Submodule.subset_span (hgbr ha hb))
            (fun b _ => by simp) (fun a _ => by simp)
            (fun a b c _ _ _ ha hb => by simpa only [add_lie] using Submodule.add_mem _ ha hb)
            (fun a b c _ _ _ hb hc => by simpa only [lie_add] using Submodule.add_mem _ hb hc)
            (fun r a b _ _ h => by simpa only [smul_lie] using Submodule.smul_mem _ r h)
            (fun r a b _ _ h => by simpa only [lie_smul] using Submodule.smul_mem _ r h)
            hx hy }
    have hgood : gen s.val ⊆ good := by
      rintro y ⟨i, hi, hy⟩
      refine ⟨i, hy, ?_⟩
      intro j x hx he
      by_cases his : i = s
      · have hj : j = 0 := by
          rw [his, ← zero_add s] at he
          exact add_right_cancel (by simpa only [zero_add] using he)
        have hx0 : x = 0 := by simpa [hj, hz] using hx
        simp [hx0, J]
      · by_cases hj : j = 0
        · have hx0 : x = 0 := by simpa [hj, hz] using hx
          simp [hx0, J]
        · have hsi : s < i := lt_of_le_of_ne hi (Ne.symm his)
          exact J.lie_mem
            (LieSubalgebra.subset_lieSpan ⟨j, grade_sum_gt hsi hj he, hx⟩)
            (LieSubalgebra.subset_lieSpan ⟨i, hsi, hy⟩)
    have hA : ∀ y : L, y ∈ Submodule.span K good := by
      intro y
      have hle : H s.val ≤ A :=
        LieSubalgebra.lieSpan_le.mpr (fun _ h => Submodule.subset_span (hgood h))
      exact hle (htop ▸ LieSubalgebra.mem_top y)
    have hprbr (x y : L) : pr s ⁅x,y⁆ ∈ J := by
      have hx : x ∈ Submodule.span K {z : L | ∃ i, z ∈ E i} := by simp [hspan]
      refine Submodule.span_induction₂ (p := fun a b _ _ => pr s ⁅a,b⁆ ∈ J) ?_
        (fun _ _ => by simp) (fun _ _ => by simp) ?_ ?_ ?_ ?_ hx (hA y)
      · rintro a b ⟨i, ha⟩ ⟨j, hb, hb'⟩
        rw [hproj s (i+j) _ (hbr _ _ _ _ ha hb)]
        split_ifs with h
        · exact hb' i a ha h.symm
        · exact J.zero_mem
      · intro a b c _ _ _ ha hb
        rw [add_lie, map_add]
        exact J.add_mem ha hb
      · intro a b c _ _ _ hb hc
        rw [lie_add, map_add]
        exact J.add_mem hb hc
      · intro r a b _ _ h
        rw [smul_lie, map_smul]
        exact J.toSubmodule.smul_mem r h
      · intro r a b _ _ h
        rw [lie_smul, map_smul]
        exact J.toSubmodule.smul_mem r h
    have hsJ : ∀ x ∈ E s, x ∈ J := by
      intro x hx
      have hx' : x ∈ Submodule.span K {z : L | ∃ a b : L, ⁅a,b⁆ = z} := by simp [hperfect]
      have hmem : pr s x ∈ J := by
        refine Submodule.span_induction (p := fun a _ => pr s a ∈ J)
          ?_ (by simp) ?_ ?_ hx'
        · rintro z ⟨a, b, rfl⟩
          exact hprbr a b
        · intro a b _ _ ha hb
          rw [map_add]
          exact J.add_mem ha hb
        · intro r a _ ha
          rw [map_smul]
          exact J.toSubmodule.smul_mem r ha
      simpa [hproj s s x hx] using hmem
    apply top_unique
    rw [← htop]
    exact LieSubalgebra.lieSpan_le.mpr (by
      rintro x ⟨i, hi, hx⟩
      by_cases he : i = s
      · subst i
        exact hsJ x hx
      · exact LieSubalgebra.subset_lieSpan ⟨i, lt_of_le_of_ne hi (fun e => he (Fin.ext e.symm)), hx⟩)
  have ht : ∀ s ≤ q, H s = ⊤ := by
    intro s hs
    induction s with
    | zero => exact hbase
    | succ s ih => exact hstep ⟨s, by omega⟩ (ih (by omega))
  have hemp : gen q = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, _⟩
    exact Nat.not_le_of_lt i.isLt hi
  have hbot : H q = ⊥ := by simp [H, hemp]
  intro x
  have hmem : x ∈ H q := ht q le_rfl ▸ LieSubalgebra.mem_top x
  simpa [hbot] using hmem

end GradedPerfect

open Polynomial

section SplitCore

variable {K L : Type*} [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
variable [FiniteDimensional K L]

theorem no_perfect_coprime_action {q : ℕ} [NeZero q]
    (hq : (q : K) ≠ 0) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (T : Module.End K L) (hT : T^q = 1)
    (hb : ∀ x y, T ⁅x,y⁆ = ⁅T x,T y⁆)
    (hfix : ∀ x, T x = x → x = 0)
    (hperfect : Submodule.span K {z : L | ∃ x y : L, ⁅x,y⁆ = z} = ⊤) :
    ∀ x : L, x = 0 := by
  let E (i : Fin q) := T.eigenspace (ζ^i.val)
  have hz : E 0 = ⊥ := by
    apply bot_unique
    intro x hx
    apply (Submodule.mem_bot K).mpr
    apply hfix
    have he := Module.End.mem_eigenspace_iff.mp hx
    simpa [E] using he
  have hbr : ∀ i j x y, x ∈ E i → y ∈ E j → ⁅x,y⁆ ∈ E (i+j) := by
    intro i j x y hx hy
    have hpow : ζ^(i+j).val = ζ^i.val * ζ^j.val := by
      rw [Fin.val_add, ← pow_add, ← Nat.mod_add_div (i.val+j.val) q, pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, mul_one]
      simp
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hb, Module.End.mem_eigenspace_iff.mp hx, Module.End.mem_eigenspace_iff.mp hy,
      smul_lie, lie_smul, smul_smul, hpow]
  have htop : ⨆ i, E i = ⊤ := by
    have hss : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C 1 hq one_ne_zero).squarefree (by simp [hT])
    apply top_unique
    rw [← hss.iSup_eigenspace_eq_top]
    apply iSup_le
    intro μ x hx
    by_cases he : x = 0
    · simp [he]
    · have hxv : T.HasEigenvector μ x := ⟨hx, he⟩
      have hμ : μ^q = 1 := by
        have hh := hxv.pow_apply q
        rw [hT, Module.End.one_apply] at hh
        exact (smul_left_injective K he) (by simpa using hh.symm)
      obtain ⟨i, hi, hζi⟩ := hζ.eq_pow_of_pow_eq_one hμ
      apply Submodule.mem_iSup_of_mem ⟨i,hi⟩
      simpa [E, hζi] using hx
  have hind : iSupIndep E :=
    T.eigenspaces_iSupIndep.comp (fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h))
  letI : DirectSum.Decomposition E :=
    DirectSum.IsInternal.chooseDecomposition E
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top E).mpr ⟨hind,htop⟩)
  let pr (i : Fin q) : L →ₗ[K] L :=
    (E i).subtype.comp ((DirectSum.component K (Fin q) (fun j => E j) i).comp
      (DirectSum.decomposeLinearEquiv E).toLinearMap)
  have hpr : ∀ i j x, x ∈ E j → pr i x = if i=j then x else 0 := by
    intro i j x hx
    change ((DirectSum.decompose E x i : E i) : L) = _
    by_cases he : i = j
    · subst j
      simp only [if_pos rfl]
      exact DirectSum.decompose_of_mem_same E hx
    · rw [if_neg he]
      exact DirectSum.decompose_of_mem_ne E hx (Ne.symm he)
  have hspan : Submodule.span K {x : L | ∃ i, x ∈ E i} = ⊤ := by
    apply top_unique
    rw [← htop]
    exact iSup_le fun i x hx => Submodule.subset_span ⟨i,hx⟩
  exact no_perfect_grading E pr hpr hz hbr hspan hperfect

end SplitCore

open Polynomial

theorem primitive_in_algClosed {K : Type*} [Field K] [IsAlgClosed K] {q : ℕ} [NeZero q]
    (hq : (q : K) ≠ 0) : ∃ ζ : K, IsPrimitiveRoot ζ q := by
  classical
  have hpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hs := separable_X_pow_sub_C (1 : K) hq one_ne_zero
  let s := nthRootsFinset q (1 : K)
  have hsCard : s.card = q := by
    change ((X ^ q - Polynomial.C (1 : K)).roots.toFinset).card = q
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  let e : (x : s) → rootsOfUnity q K := fun x => by
    have hroot := (mem_nthRootsFinset hpos 1).mp x.property
    have hnz : x.val ≠ 0 := by
      intro hx
      simp [hx, hpos.ne'] at hroot
    refine ⟨Units.mk0 x.val hnz, ?_⟩
    apply (mem_rootsOfUnity _ _).mpr
    apply Units.ext
    simpa using hroot
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (congrArg (fun u : rootsOfUnity q K => (u.val : K)) h)
  have hle := Nat.card_le_card_of_injective e he
  have hEq : Nat.card s = q := by simpa [Nat.card_eq_fintype_card] using hsCard
  have hle' : q ≤ Nat.card (rootsOfUnity q K) := hEq ▸ hle
  exact (HasEnoughRootsOfUnity.of_card_le hle').prim

open scoped TensorProduct

section SplitAction

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable [FiniteDimensional F L]

/- Remove the characteristic-power part of the order and extend scalars to split the coprime action. -/
theorem no_perfect_action {p : ℕ} [Fact p.Prime] [CharP F p]
    (T : Module.End F L) {m : ℕ} (hm : 0 < m) (hT : T^m = 1)
    (hb : ∀ x y, T ⁅x,y⁆ = ⁅T x,T y⁆)
    (hfix : ∀ x, T x = x → x = 0)
    (hperfect : Submodule.span F {z : L | ∃ x y : L, ⁅x,y⁆ = z} = ⊤) :
    ∀ x : L, x = 0 := by
  classical
  rcases subsingleton_or_nontrivial L with h | h
  · exact fun x => Subsingleton.elim x 0
  let q := m.divMaxPow p
  let r := p ^ padicValNat p m
  have hrq : r*q = m := Nat.pow_padicValNat_mul_divMaxPow p m
  have hq : q ≠ 0 := by
    intro he
    rw [he, mul_zero] at hrq
    omega
  letI : NeZero q := ⟨hq⟩
  have hqp : ¬p ∣ q := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hm.ne'
  have hU : (T^r)^q = 1 := by rw [← pow_mul, hrq, hT]
  have hTdiff : Function.Injective (⇑(T - (1 : Module.End F L))) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    apply (Submodule.mem_bot F).mpr
    exact hfix x (sub_eq_zero.mp hx)
  let E := Module.End F L
  have hAlg : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  letI : CharP E p := by
    refine ⟨fun a => ?_⟩
    rw [← CharP.cast_eq_zero_iff F p a]
    constructor
    · intro ha
      apply hAlg
      simpa only [map_natCast, map_zero] using ha
    · intro ha
      simpa only [map_natCast, map_zero] using congrArg (algebraMap F E) ha
  have hpowDiff : (T-1)^r = T^r-1 := by
    dsimp only [r]
    rw [sub_pow_char_pow_of_commute p _ (Commute.one_right T), one_pow]
  have hUd : Function.Injective (⇑(T^r - (1 : Module.End F L))) := by
    rw [← hpowDiff]
    intro x y he
    simp only [Module.End.pow_apply] at he
    exact hTdiff.iterate r he
  have hbrExp (a : ℕ) (x y : L) : (T^a) ⁅x,y⁆ = ⁅(T^a) x,(T^a) y⁆ := by
    induction a with
    | zero => simp
    | succ a ih => simp only [pow_succ', Module.End.mul_apply, ih, hb]
  let K := AlgebraicClosure F
  let M := TensorProduct F K L
  let U : Module.End K M := (T^r).baseChange K
  have hUt (a : K) (x : L) : U (a ⊗ₜ[F] x) = a ⊗ₜ[F] (T^r) x :=
    LinearMap.baseChange_tmul (A := K) (T^r) a x
  have hKq : (q : K) ≠ 0 := fun hz => hqp ((CharP.cast_eq_zero_iff K p q).mp hz)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ q := primitive_in_algClosed hKq
  have hUpow (n : ℕ) (a : K) (x : L) : (U^n) (a ⊗ₜ[F] x) = a ⊗ₜ[F] ((T^r)^n) x := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, ih, hUt]
  have hUq : U^q = 1 := by
    ext x
    change (U^q) ((1 : K) ⊗ₜ[F] x) = (1 : Module.End K M) ((1 : K) ⊗ₜ[F] x)
    rw [hUpow, hU, Module.End.one_apply, Module.End.one_apply]
  let V : L →ₗ⁅F⁆ L :=
    { toLinearMap := T^r
      map_lie' := by intro x y; exact hbrExp r x y }
  have hUbr (x y : M) : U ⁅x,y⁆ = ⁅U x,U y⁆ :=
    (LieAlgebra.ExtendScalars.map (AlgHom.id F K) V).map_lie x y
  let e := LinearEquiv.ofBijective (T^r-1)
    ⟨hUd, LinearMap.surjective_of_injective hUd⟩
  have he : (e.baseChange F K).toLinearMap = U-1 := by
    ext x
    change (LinearMap.baseChange K (T^r-1)) ((1 : K) ⊗ₜ[F] x) =
      (U-1) ((1 : K) ⊗ₜ[F] x)
    calc
      _ = (1 : K) ⊗ₜ[F] (T^r-1) x := LinearMap.baseChange_tmul (T^r-1) _ _
      _ = _ := by rw [LinearMap.sub_apply, TensorProduct.tmul_sub, LinearMap.sub_apply,
        Module.End.one_apply, Module.End.one_apply, hUt]
  have hUfix (x : M) (hx : U x = x) : x = 0 := by
    apply (e.baseChange F K).injective
    change (e.baseChange F K).toLinearMap x = (e.baseChange F K).toLinearMap 0
    rw [he, LinearMap.sub_apply, Module.End.one_apply, hx, sub_self, map_zero]
  have hMperfect : Submodule.span K {z : M | ∃ x y : M, ⁅x,y⁆ = z} = ⊤ := by
    let W := Submodule.span K {z : M | ∃ x y : M, ⁅x,y⁆ = z}
    have htm (x : L) (a : K) : a ⊗ₜ[F] x ∈ W := by
      have hx : x ∈ Submodule.span F {z : L | ∃ u v : L, ⁅u,v⁆ = z} := by simp [hperfect]
      refine Submodule.span_induction (p := fun t _ => a ⊗ₜ[F] t ∈ W) ?_ ?_ ?_ ?_ hx
      · rintro z ⟨u,v,rfl⟩
        apply Submodule.subset_span
        refine ⟨a ⊗ₜ[F] u, 1 ⊗ₜ[F] v, ?_⟩
        rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      · simp
      · intro u v _ _ hu hv
        rw [TensorProduct.tmul_add]
        exact W.add_mem hu hv
      · intro c u _ hu
        have hr : c • (a ⊗ₜ[F] u) ∈ W := (W.restrictScalars F).smul_mem c hu
        rw [TensorProduct.tmul_smul]
        exact hr
    have hall (z : M) : z ∈ W := by
      induction z using TensorProduct.induction_on with
      | zero => exact W.zero_mem
      | tmul a x => exact htm x a
      | add x y hx hy => exact W.add_mem hx hy
    exact top_unique fun z _ => hall z
  have hf := no_perfect_coprime_action hKq ζ hζ U hUq hUbr hUfix hMperfect
  intro x
  have ht : (1 : K) ⊗ₜ[F] x = 0 := hf _
  let f : F →ₗ[F] K := Algebra.linearMap F K
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := L) f (algebraMap F K).injective
  have hx : (1 : F) ⊗ₜ[F] x = 0 := by
    apply hi
    rw [map_zero]
    change f 1 ⊗ₜ[F] x = 0
    have h1 : f 1 = (1 : K) := (algebraMap F K).map_one
    rwa [h1]
  have hh := congrArg (TensorProduct.lid F L) hx
  simpa using hh

end SplitAction

section Graph

variable {p : ℕ} [Fact p.Prime]
variable {L : Type*} [LieRing L] [LieAlgebra (ZMod p) L] [Finite L]
variable {G : Type*} [Group G]

/- A bracket-compatible action graph induces a fixed-point-free automorphism on a perfect Lie algebra quotient. -/
theorem trivial_perfect_graph
    (P : Multiplicative L →* G) (φ : MulAut G)
    (hfix : ∀ x, φ x = x → x = 1)
    (hs : ∀ x : L, ∃ y : L, φ (P (Multiplicative.ofAdd x)) = P (Multiplicative.ofAdd y))
    (hb : ∀ x y u v : L, φ (P (Multiplicative.ofAdd x)) = P (Multiplicative.ofAdd u) →
      φ (P (Multiplicative.ofAdd y)) = P (Multiplicative.ofAdd v) →
      φ (P (Multiplicative.ofAdd ⁅x,y⁆)) = P (Multiplicative.ofAdd ⁅u,v⁆))
    (hperfect : Submodule.span (ZMod p) {z : L | ∃ x y : L, ⁅x,y⁆ = z} = ⊤) :
    ∀ x : L, P (Multiplicative.ofAdd x) = 1 := by
  classical
  let f (x : L) := P (Multiplicative.ofAdd x)
  have f0 : f 0 = 1 := P.map_one
  have fa (x y : L) : f (x+y) = f x * f y := P.map_mul _ _
  have fn (x : L) : f (-x) = (f x)⁻¹ := P.map_inv _
  choose g hg using hs
  have hg' (x : L) : f (g x) = φ (f x) := (hg x).symm
  let A : AddSubgroup L :=
    { carrier := {x | f x = 1}
      zero_mem' := f0
      add_mem' := by intro x y hx hy; change f (x+y) = 1; rw [fa, hx, hy, one_mul]
      neg_mem' := by intro x hx; change f (-x) = 1; rw [fn, hx, inv_one] }
  let K := AddSubgroup.toZModSubmodule p A
  let I : LieIdeal (ZMod p) L :=
    { toSubmodule := K
      lie_mem := by
        intro x y hy
        change f y = 1 at hy
        change f ⁅x,y⁆ = 1
        apply φ.injective
        have hy0 : φ (f y) = f 0 := by rw [hy, f0, map_one]
        have he := hb x y (g x) 0 (hg x) hy0
        change φ (f ⁅x,y⁆) = f ⁅g x,0⁆ at he
        rw [lie_zero, f0] at he
        simpa only [map_one] using he }
  let Q := L ⧸ I
  let q : L →ₗ⁅ZMod p⁆ Q :=
    { toLinearMap := I.toSubmodule.mkQ
      map_lie' := by intro x y; exact LieSubmodule.Quotient.mk_bracket I x y }
  have hq : Function.Surjective q := I.toSubmodule.mkQ_surjective
  have qzero : q 0 = 0 := q.toLinearMap.map_zero
  have qadd (x y : L) : q (x+y) = q x + q y := q.toLinearMap.map_add _ _
  have qsmul (r : ZMod p) (x : L) : q (r • x) = r • q x := q.toLinearMap.map_smul _ _
  have hqeq (x y : L) : q x = q y ↔ f x = f y := by
    change Submodule.Quotient.mk (p := I.toSubmodule) x =
      Submodule.Quotient.mk (p := I.toSubmodule) y ↔ _
    rw [Submodule.Quotient.eq]
    change f (x-y) = 1 ↔ _
    rw [sub_eq_add_neg, fa, fn, mul_inv_eq_one]
  let h : L →+ Q :=
    { toFun := fun x => q (g x)
      map_zero' := by
        change q (g 0) = 0
        rw [← qzero, hqeq, hg', f0, map_one]
      map_add' := by
        intro x y
        change q (g (x+y)) = q (g x) + q (g y)
        rw [← qadd, hqeq, hg', fa, fa, hg', hg', map_mul] }
  let hlin := h.toZModLinearMap p
  have hker : I.toSubmodule ≤ hlin.ker := by
    intro x hx
    change f x = 1 at hx
    change q (g x) = 0
    rw [← qzero, hqeq, hg', hx, map_one, f0]
  let T : Module.End (ZMod p) Q := I.toSubmodule.liftQ hlin hker
  have hT (x : L) : T (q x) = q (g x) := rfl
  have hTbr (x y : Q) : T ⁅x,y⁆ = ⁅T x,T y⁆ := by
    obtain ⟨x,rfl⟩ := hq x
    obtain ⟨y,rfl⟩ := hq y
    rw [← q.map_lie, hT, hT, hT, ← q.map_lie, hqeq, hg']
    exact hb x y (g x) (g y) (hg x) (hg y)
  have hTfix (x : Q) (hx : T x = x) : x = 0 := by
    obtain ⟨x,rfl⟩ := hq x
    rw [hT, hqeq, hg'] at hx
    rw [← qzero, hqeq, f0]
    exact hfix (f x) hx
  have hi : Function.Injective T := by
    intro x y he
    obtain ⟨x,rfl⟩ := hq x
    obtain ⟨y,rfl⟩ := hq y
    rw [hT, hT, hqeq, hg', hg'] at he
    exact (hqeq _ _).mpr (φ.injective he)
  letI : Finite Q := Finite.of_surjective q hq
  let E := LinearEquiv.ofBijective T ⟨hi, Finite.surjective_of_injective hi⟩
  letI : Finite (Q ≃ₗ[ZMod p] Q) :=
    Finite.of_injective (fun u (x : Q) => u x) (fun _ _ h => LinearEquiv.ext (congrFun h))
  have horder : 0 < orderOf E := orderOf_pos E
  have hpow : T ^ orderOf E = 1 := by
    ext x
    rw [Module.End.pow_apply, Module.End.one_apply]
    have he := congrArg (fun e : Q ≃ₗ[ZMod p] Q => e x) (pow_orderOf_eq_one E)
    rw [LinearEquiv.pow_apply] at he
    exact he
  have hQperfect : Submodule.span (ZMod p) {z : Q | ∃ x y : Q, ⁅x,y⁆ = z} = ⊤ := by
    let W := Submodule.span (ZMod p) {z : Q | ∃ x y : Q, ⁅x,y⁆ = z}
    apply top_unique
    intro z _
    obtain ⟨z,rfl⟩ := hq z
    have hz : z ∈ Submodule.span (ZMod p) {z : L | ∃ x y : L, ⁅x,y⁆ = z} := by simp [hperfect]
    refine Submodule.span_induction (p := fun x _ => q x ∈ W) ?_ (by simp) ?_ ?_ hz
    · rintro z ⟨x,y,rfl⟩
      rw [q.map_lie]
      exact Submodule.subset_span ⟨q x,q y,rfl⟩
    · intro x y _ _ hx hy
      rw [qadd]
      exact W.add_mem hx hy
    · intro r x _ hx
      rw [qsmul]
      exact W.smul_mem r hx
  have hzero := no_perfect_action (p := p) T horder hpow hTbr hTfix hQperfect
  intro x
  have hx : q x = q 0 := (hzero (q x)).trans qzero.symm
  simpa only [f0] using (hqeq x 0).mp hx

end Graph

/- A finite coloring of differences has a monochromatic triangle once the vertex set is large enough. -/
theorem schur_diff {α : Type*} :
    ∀ k : ℕ, ∃ N : ℕ, ∀ (χ : ℕ → α) (C : Finset α) (A : Finset ℕ),
    C.card = k → N ≤ A.card →
    (∀ a ∈ A, ∀ b ∈ A, b < a → χ (a-b) ∈ C) →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, c < b ∧ b < a ∧
      χ (b-c) = χ (a-b) ∧ χ (a-b) = χ (a-c) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨2, ?_⟩
    intro χ C A hC hA hχ
    exfalso
    have hC0 : C = ∅ := Finset.card_eq_zero.mp hC
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    rcases lt_or_gt_of_ne hab with h | h
    · simpa [hC0] using hχ b hb a ha h
    · simpa [hC0] using hχ a ha b hb h
  | succ k ih =>
    obtain ⟨N', hN'⟩ := ih
    refine ⟨(k+1)*N'+2, ?_⟩
    intro χ C A hC hA hχ
    have hn : A.Nonempty := Finset.card_pos.mp (by omega)
    let c := A.min' hn
    have hc : c ∈ A := Finset.min'_mem A hn
    have hlt (a : ℕ) (ha : a ∈ A.erase c) : c < a :=
      lt_of_le_of_ne (Finset.min'_le A a (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha).symm
    have hmaps : ∀ a ∈ A.erase c, χ (a-c) ∈ C :=
      fun a ha => hχ a (Finset.mem_of_mem_erase ha) c hc (hlt a ha)
    have hcard : C.card * N' < (A.erase c).card := by
      rw [hC, Finset.card_erase_of_mem hc]
      omega
    obtain ⟨d, hd, hlarge⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
    let F := (A.erase c).filter (fun a => χ (a-c) = d)
    have hF (a : ℕ) (ha : a ∈ F) : a ∈ A ∧ c < a ∧ χ (a-c) = d := by
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
      exact ⟨Finset.mem_of_mem_erase ha, hlt a ha, he⟩
    by_cases h : ∃ a ∈ F, ∃ b ∈ F, b < a ∧ χ (a-b) = d
    · obtain ⟨a, ha, b, hb, hab, habd⟩ := h
      exact ⟨a, (hF a ha).1, b, (hF b hb).1, c, hc,
        (hF b hb).2.1, hab, (hF b hb).2.2.trans habd.symm,
        habd.trans (hF a ha).2.2.symm⟩
    · have hc' : (C.erase d).card = k := by
        rw [Finset.card_erase_of_mem hd, hC]
        omega
      have hχ' : ∀ a ∈ F, ∀ b ∈ F, b < a → χ (a-b) ∈ C.erase d := by
        intro a ha b hb hab
        exact Finset.mem_erase.mpr
          ⟨fun he => h ⟨a,ha,b,hb,hab,he⟩, hχ a (hF a ha).1 b (hF b hb).1 hab⟩
      obtain ⟨a, ha, b, hb, c', hc', hr⟩ := hN' χ (C.erase d) F hc' hlarge.le hχ'
      exact ⟨a, (hF a ha).1, b, (hF b hb).1, c', (hF c' hc').1, hr⟩

theorem schur_bound (α : Type*) [Finite α] :
    ∃ N : ℕ, ∀ χ : ℕ → α, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b ≤ N ∧
      χ a = χ b ∧ χ b = χ (a+b) := by
  classical
  letI := Fintype.ofFinite α
  obtain ⟨N, hN⟩ := schur_diff (α := α) (Fintype.card α)
  refine ⟨N, ?_⟩
  intro χ
  obtain ⟨a, ha, b, hb, c, hc, hcb, hba, he₁, he₂⟩ :=
    hN χ Finset.univ (Finset.range N) (Finset.card_univ)
      (by simp) (fun _ _ _ _ _ => Finset.mem_univ _)
  have ha' := Finset.mem_range.mp ha
  refine ⟨b-c, a-b, by omega, by omega, by omega, he₁, ?_⟩
  rwa [show b-c+(a-b)=a-c by omega]


end Shalev

open Shalev

theorem OMA.solution : type_of% @OMA.S_mo_504499.main := by
  classical
  intro p n hp hp3 hn2 _m _hm
  letI : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := by omega
  let L := traceless (ZMod p) (Fin n)
  haveI : Finite L := Finite.of_injective Subtype.val (fun _ _ h => Subtype.ext h)
  obtain ⟨B,hB⟩ := schur_bound (Set (L × L))
  refine ⟨B, ?_⟩
  intro k N _hnormal hN φ _horder hfix
  let χ := layerGraph N hp3 hn hN φ
  obtain ⟨a,b,ha,hb,hab,hcol₁,hcol₂⟩ := hB χ
  have hab0 : 0 < a+b := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hperfect := perfect_traceless (K := ZMod p) (⟨0,hn⟩ : Fin n) h2
  have hproj : ∀ x, layerProj N ha hn x = 1 := by
    intro x
    have hTrivial := trivial_perfect_graph
      (layerProj N ha hn) (induced N hp3 hn hN φ ha)
      (induced_fixed_free N hp3 hn hN φ ha hfix)
      (induced_preserves_layer N hp3 hn hN φ ha) (by
        intro u v w z hu hv
        have hv' := (mem_layerGraph N hp3 hn hN φ ha v z).mpr hv
        change (v,z) ∈ χ a at hv'
        rw [hcol₁] at hv'
        have hvb := (mem_layerGraph N hp3 hn hN φ hb v z).mp hv'
        have hbr := induced_layer_bracket N hp3 hn hN φ ha hb u v w z hu hvb
        have hab' := (mem_layerGraph N hp3 hn hN φ hab0 ⁅u,v⁆ ⁅w,z⁆).mpr hbr
        change (⁅u,v⁆, ⁅w,z⁆) ∈ χ (a+b) at hab'
        rw [← hcol₂, ← hcol₁] at hab'
        exact (mem_layerGraph N hp3 hn hN φ ha ⁅u,v⁆ ⁅w,z⁆).mp hab')
      hperfect
    exact hTrivial x.toAdd
  have hEq := D_eq_next_of_proj_trivial N hn ha hproj
  have hz := D_bot_of_eq_succ N hp3 hn hN a ha hEq
  apply bot_unique
  exact (derived_le_D N B).trans ((D_antitone N (by omega : a ≤ B+1)).trans (le_of_eq hz))
