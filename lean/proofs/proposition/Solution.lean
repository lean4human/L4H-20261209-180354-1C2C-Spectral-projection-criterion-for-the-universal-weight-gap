import Target

open Module Module.End Finset Matrix
open scoped RealInnerProductSpace BigOperators

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma isometry_of_equal_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (x y : V) (h : ‖x‖ = ‖y‖) :
    ∃ U : V ≃ₗᵢ[ℝ] V, U x = y := by
  let K : Submodule ℝ V := ℝ ∙ (x-y)
  let U := Kᗮ.reflection
  have hsum : x+y ∈ Kᗮ := by
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm y x, h]
      ring)
  have hdiff : x-y ∈ K := Submodule.mem_span_singleton_self _
  have hplus : U x + U y = x+y := by
    rw [← map_add]
    exact Submodule.reflection_mem_subspace_eq_self hsum
  have hminus : U x - U y = -(x-y) := by
    rw [← map_sub]
    exact (Submodule.reflection_orthogonal_apply K _).trans
      (congrArg Neg.neg (Submodule.reflection_mem_subspace_eq_self hdiff))
  refine ⟨U, ?_⟩
  apply (smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0))
  change (2 : ℝ) • U x = (2 : ℝ) • y
  rw [two_smul, two_smul]
  calc
    U x + U x = (U x + U y) + (U x - U y) := by abel
    _ = y + y := by rw [hplus, hminus]; abel

private lemma basis_with_coordinates {m : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin m) ℝ V)
    (u : V) (x : Eucl m) (h : ‖x‖ = ‖u‖) :
    ∃ c : OrthonormalBasis (Fin m) ℝ V, c.repr u = x := by
  obtain ⟨U, hU⟩ := isometry_of_equal_norm (b.repr.symm x) u (by simpa using h)
  refine ⟨b.map U, ?_⟩
  apply (b.map U).repr.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hU.symm

private def euclColumn {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : Eucl n :=
  WithLp.toLp 2 (fun i => v i j)

private lemma inner_col {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ) (u : Eucl n) (j : Fin n) :
    weightU v u j = inner ℝ (euclColumn v j) u ^ 2 := by
  simp [weightU, euclColumn, PiLp.inner_apply, mul_comm]

private lemma matrix_basis {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ)
    (hv : v.transpose * v = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (Eucl n), ∀ i, b i = euclColumn v i := by
  have horth : Orthonormal ℝ (euclColumn v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congr_fun (congr_fun hv i) j
    simpa [euclColumn, PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  have hspan := horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨OrthonormalBasis.mk horth hspan.ge, ?_⟩
  intro i
  exact congrFun (OrthonormalBasis.coe_mk horth hspan.ge) i

private lemma eigen_column {n : ℕ} {H v : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (h : H * v = v * Matrix.diagonal lam) (j : Fin n) :
    euclColumn v j ∈ eigSp H (lam j) := by
  apply mem_eigenspace_iff.mpr
  ext i
  have he := congr_fun (congr_fun h i) j
  rw [Matrix.mul_diagonal] at he
  change (∑ k, H i k * v k j) = lam j * v i j
  simpa [Matrix.mul_apply, mul_comm] using he

private lemma weight_of_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Eucl n))
    (u : Eucl n) (j : Fin n) :
    weightU (Matrix.of fun i j => b j i) u j = inner ℝ (b j) u ^ 2 := by
  rw [inner_col]
  rfl

private lemma basis_matrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (Eucl n)) (lam : Fin n → ℝ)
    (h : ∀ j, b j ∈ eigSp H (lam j)) :
    IsOrthEigenbasis H (Matrix.of fun i j => b j i) lam := by
  constructor
  · ext i j
    have he := (orthonormal_iff_ite.mp b.orthonormal) i j
    simpa [PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using he
  · ext i j
    rw [Matrix.mul_diagonal]
    have he := congrArg (fun (x : Eucl n) => x i) (mem_eigenspace_iff.mp (h j))
    change (∑ k, H i k * b j k) = lam j * b j i at he
    simpa [Matrix.mul_apply, mul_comm] using he

private noncomputable def restrictedBasis {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (b : OrthonormalBasis (Fin n) ℝ (Eucl n)) (lam : Fin n → ℝ)
    (h : ∀ j, b j ∈ eigSp H (lam j)) (μ : ℝ) :
    OrthonormalBasis {j : Fin n // lam j = μ} ℝ (eigSp H μ) := by
  classical
  let w : {j : Fin n // lam j = μ} → eigSp H μ :=
    fun ⟨i,hi⟩ => ⟨b i, by rw [← hi]; exact h i⟩
  have horth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (b i) (b j) = _
    rw [orthonormal_iff_ite.mp b.orthonormal]
    simp only [Subtype.ext_iff]
  have hspan : (Submodule.span ℝ (Set.range w))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have hzero (i : Fin n) : inner ℝ (b i) (z : Eucl n) = 0 := by
      by_cases hi : lam i = μ
      · have hw : w ⟨i,hi⟩ ∈ Submodule.span ℝ (Set.range w) :=
          Submodule.subset_span (Set.mem_range_self (f := w) ⟨i,hi⟩)
        exact (Submodule.mem_orthogonal _ z).1 hz (w ⟨i,hi⟩) hw
      · exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).orthogonalFamily_eigenspaces
          hi ⟨b i, h i⟩ z
    have he := b.sum_repr' (z : Eucl n)
    simp only [hzero, zero_smul, Finset.sum_const_zero] at he
    exact Subtype.ext he.symm
  exact OrthonormalBasis.mkOfOrthogonalEqBot horth hspan

private lemma restrictedBasis_apply {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (b : OrthonormalBasis (Fin n) ℝ (Eucl n)) (lam : Fin n → ℝ)
    (h : ∀ j, b j ∈ eigSp H (lam j)) (μ : ℝ) (j : {j : Fin n // lam j = μ}) :
    (restrictedBasis H hH b lam h μ j : Eucl n) = b j := by
  unfold restrictedBasis
  rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]

private lemma fibre_mass {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (b : OrthonormalBasis (Fin n) ℝ (Eucl n)) (lam : Fin n → ℝ)
    (h : ∀ j, b j ∈ eigSp H (lam j)) (μ : ℝ) (u : Eucl n) :
    (∑ j : {j : Fin n // lam j = μ}, (inner ℝ (b j) u)^2) = projMass H μ u := by
  classical
  let c := restrictedBasis H hH b lam h μ
  let w := (eigSp H μ).orthogonalProjectionOnto u
  have hm := c.sum_sq_inner_right w
  change (∑ j, (inner ℝ (c j) w)^2) = ‖w‖ ^ 2 at hm
  simp only [w, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    c, restrictedBasis_apply] at hm
  exact hm

private lemma greater_weight {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (u : Eucl n) (μ0 : ℝ) (hμ0 : eigSp H μ0 ≠ ⊥) (hmax : ∀ μ : ℝ, eigSp H μ ≠ ⊥ → μ ≤ μ0)
    (hgap : ∃ μ : ℝ, eigSp H μ ≠ ⊥ ∧ μ < μ0 ∧
      projMass H μ0 u < projMass H μ u / (finrank ℝ (eigSp H μ) : ℝ)) :
    UnivGap H u := by
  classical
  intro v lam hv i hi
  obtain ⟨b,hb⟩ := matrix_basis v hv.1
  have h (j : Fin n) : b j ∈ eigSp H (lam j) := hb j ▸ eigen_column hv.2 j
  have hwt (j : Fin n) : weightU v u j = (inner ℝ (b j) u)^2 := by rw [inner_col, hb]
  have hnonbot : eigSp H (lam i) ≠ ⊥ :=
    fun hbot => b.toBasis.ne_zero i (by simpa [hbot] using h i)
  have htop : lam i ≤ μ0 := hmax _ hnonbot
  have heq : lam i = μ0 := by
    let c := restrictedBasis H hH b lam h μ0
    have hr : 0 < finrank ℝ (eigSp H μ0) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hμ0)
    rw [Module.finrank_eq_card_basis c.toBasis, Fintype.card_pos_iff] at hr
    obtain ⟨j⟩ := hr
    exact htop.antisymm (by simpa only [j.property] using hi j)
  have hmass : weightU v u i ≤ projMass H μ0 u := by
    rw [← fibre_mass H hH b lam h μ0 u, hwt]
    let t (j : {j : Fin n // lam j = μ0}) : ℝ := (inner ℝ (b j) u)^2
    let j0 : {j : Fin n // lam j = μ0} := ⟨i,heq⟩
    have hsingle : t j0 ≤ ∑ j, t j :=
      Finset.single_le_sum (f := t) (fun j _ => sq_nonneg _) (Finset.mem_univ j0)
    exact hsingle
  obtain ⟨μ,hμ,hμ0,hgreater⟩ := hgap
  let c := restrictedBasis H hH b lam h μ
  have hcard : finrank ℝ (eigSp H μ) = Fintype.card {j : Fin n // lam j = μ} :=
    Module.finrank_eq_card_basis c.toBasis
  have hrank : 0 < (finrank ℝ (eigSp H μ) : ℝ) := by
    exact_mod_cast (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hμ))
  by_contra! hbnd
  have hsum : projMass H μ u ≤ (finrank ℝ (eigSp H μ) : ℝ) * projMass H μ0 u := by
    rw [← fibre_mass H hH b lam h μ u, hcard]
    calc
      _ ≤ ∑ _j : {j : Fin n // lam j = μ}, projMass H μ0 u := by
        apply Finset.sum_le_sum
        intro j _
        have hne : (j : Fin n) ≠ i := by
          intro hh
          have := j.property
          rw [hh, heq] at this
          exact hμ0.ne this.symm
        exact (by rw [← hwt]; exact (hbnd j hne).trans hmass)
      _ = _ := by simp [nsmul_eq_mul]
  have := (lt_div_iff₀ hrank).1 hgreater
  linarith

private lemma prescribed_weights {m : ℕ} (hm : 0 < m)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin m) ℝ V) (u : V) (concentrate : Bool) :
    ∃ c : OrthonormalBasis (Fin m) ℝ V, ∀ i : Fin m,
      (inner ℝ (c i) u)^2 =
        if concentrate then (if i.val = 0 then ‖u‖^2 else 0) else ‖u‖^2 / m := by
  classical
  let z : Fin m := ⟨0,hm⟩
  let q : ℝ := ‖u‖^2 / m
  let x : Eucl m := if concentrate then EuclideanSpace.single z ‖u‖
    else WithLp.toLp 2 (fun _ : Fin m => Real.sqrt q)
  have hn : ‖x‖ = ‖u‖ := by
    cases concentrate
    · have hsq : ‖x‖^2 = ‖u‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hq : 0 ≤ q := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        simp only [x, Bool.false_eq_true, ite_false, PiLp.toLp_apply, Real.sq_sqrt hq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [q]
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
      nlinarith [norm_nonneg x, norm_nonneg u]
    · simp [x, PiLp.norm_single]
  obtain ⟨c,hc⟩ := basis_with_coordinates b u x hn
  refine ⟨c,fun i => ?_⟩
  have hci : inner ℝ (c i) u = x i := by
    rw [← OrthonormalBasis.repr_apply_apply, hc]
  rw [hci]
  cases concentrate
  · exact Real.sq_sqrt (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  · by_cases he : i = z
    · subst i
      simp [x, z]
    · have hn : i.val ≠ 0 := fun hz => he (Fin.ext hz)
      simp [x, z, hn, he]

private lemma no_gap_when_means_small {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (u : Eucl n) (μ0 : ℝ) (hμ0 : eigSp H μ0 ≠ ⊥)
    (hmax : ∀ μ : ℝ, eigSp H μ ≠ ⊥ → μ ≤ μ0)
    (hsmall : ∀ μ : ℝ, eigSp H μ ≠ ⊥ → μ < μ0 →
      projMass H μ u / (finrank ℝ (eigSp H μ) : ℝ) ≤ projMass H μ0 u) :
    ¬ UnivGap H u := by
  classical
  intro gap
  let T := H.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let Λ := Eigenvalues T
  let : Fintype Λ := Fintype.ofFinite _
  let D (μ : Λ) := finrank ℝ (eigSp H μ.val)
  let p (μ : Λ) : eigSp H μ.val := (eigSp H μ.val).orthogonalProjectionOnto u
  have chooseBasis (μ : Λ) :
      ∃ c : OrthonormalBasis (Fin (D μ)) ℝ (eigSp H μ.val), ∀ i : Fin (D μ),
        (inner ℝ (c i) (p μ))^2 =
          if μ.val = μ0 then (if i.val = 0 then projMass H μ.val u else 0)
          else projMass H μ.val u / D μ := by
    have hm : 0 < D μ :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr μ.property)
    obtain ⟨c,hc⟩ := prescribed_weights hm (stdOrthonormalBasis ℝ (eigSp H μ.val))
      (p μ) (decide (μ.val = μ0))
    refine ⟨c,fun i => ?_⟩
    simpa [p, projMass] using hc i
  choose c hc using chooseBasis
  let bAll := hT.direct_sum_isInternal.collectedOrthonormalBasis hT.orthogonalFamily_eigenspaces' c
  have hall (a : Σ μ : Λ, Fin (D μ)) : bAll a = (c a.1 a.2 : Eucl n) := by
    simp [bAll, DirectSum.IsInternal.collectedOrthonormalBasis]
    rfl
  have hcard : Fintype.card (Σ μ : Λ, Fin (D μ)) = n := by
    rw [← Module.finrank_eq_card_basis bAll.toBasis]
    simp
  let e := Fintype.equivFinOfCardEq hcard
  let b := bAll.reindex e
  let lam (j : Fin n) : ℝ := (e.symm j).1.val
  let v : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  have hcol (j : Fin n) : b j = (c (e.symm j).1 (e.symm j).2 : Eucl n) := by
    simpa [b] using hall (e.symm j)
  have hb : IsOrthEigenbasis H v lam := basis_matrix H b lam fun j => by
    rw [hcol]
    exact (c (e.symm j).1 (e.symm j).2).property
  have hweight (j : Fin n) : weightU v u j =
      if lam j = μ0 then (if (e.symm j).2.val = 0 then projMass H (lam j) u else 0)
      else projMass H (lam j) u / D (e.symm j).1 := by
    rw [weight_of_basis, hcol, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hc (e.symm j).1 (e.symm j).2
  let top : Λ := ⟨μ0,hμ0⟩
  have hD : 0 < D top :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hμ0)
  let i := e ⟨top,⟨0,hD⟩⟩
  have hindex : e.symm i = ⟨top,⟨0,hD⟩⟩ := e.symm_apply_apply _
  have hitop : lam i = μ0 := by
    dsimp only [lam]
    rw [hindex]
    rfl
  have hiw : weightU v u i = projMass H μ0 u := by
    have hi0 := congrArg (fun a : (Σ μ : Λ, Fin (D μ)) => a.2.val) hindex
    change (e.symm i).2.val = 0 at hi0
    simp [hweight, hitop, hi0]
  have hjle (j : Fin n) : lam j ≤ μ0 := hmax _ (e.symm j).1.property
  obtain ⟨j,_,hj⟩ := gap v lam hb i (fun j => hitop ▸ hjle j)
  have hwle : weightU v u j ≤ projMass H μ0 u := by
    rw [hweight]
    by_cases he : lam j = μ0
    · simp [he]
      split <;> first | rfl | exact sq_nonneg _
    · rw [ite_eq_right he]
      exact hsmall _ (e.symm j).1.property ((hjle j).lt_of_ne he)
  exact (hiw ▸ hj).not_ge hwle

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ H hH u _ μ0 hμ0 hmax
  refine ⟨?_, greater_weight H hH u μ0 hμ0 hmax⟩
  intro gap
  by_contra! hsmall
  exact (no_gap_when_means_small H hH u μ0 hμ0 hmax hsmall) gap
