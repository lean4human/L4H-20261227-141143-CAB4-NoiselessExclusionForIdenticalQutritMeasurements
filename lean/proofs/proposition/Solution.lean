import Target

private lemma fin3_third_eq {x y z w : Fin 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hwx : w ≠ x) (hwy : w ≠ y) : w = z := by
  ext
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hw := w.isLt
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hxz' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hyz' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have hwx' : w.val ≠ x.val := fun h => hwx (Fin.ext h)
  have hwy' : w.val ≠ y.val := fun h => hwy (Fin.ext h)
  omega

private lemma fin3_cases_three {x y z w : Fin 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : w = x ∨ w = y ∨ w = z := by
  by_cases hwx : w = x
  · exact Or.inl hwx
  · by_cases hwy : w = y
    · exact Or.inr (Or.inl hwy)
    · exact Or.inr (Or.inr (fin3_third_eq hxy hxz hyz hwx hwy))

private lemma fin3_no_four_indep_connected
    (A : Fin 4 → Fin 3 → Prop) (P : Fin 3 → Fin 3 → Prop)
    (hind : ∀ a i j, A a i → A a j → ¬ P i j)
    (hconn : ∀ a b, a ≠ b → ∃ i j, A a i ∧ A b j ∧ P i j) : False := by
  have hnot_all : ∀ a, ¬ (A a 0 ∧ A a 1 ∧ A a 2) := by
    intro a ⟨h0, h1, h2⟩
    have hb : ∃ b : Fin 4, a ≠ b := by
      fin_cases a
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases hb with ⟨b, hab⟩
    rcases hconn a b hab with ⟨i, j, hi, _, hij⟩
    have hj : A a j := by fin_cases j <;> assumption
    exact hind a i j hi hj hij
  have hpair_contra : ∀ (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
      (∀ a, ¬ (A a x ∧ A a y)) := by
    intro x y z hxy hxz hyz a ⟨hax, hay⟩
    have hother_z : ∀ b, b ≠ a → A b z := by
      intro b hba
      rcases hconn a b hba.symm with ⟨i, j, hai, hbj, hij⟩
      have hjx : j ≠ x := fun h => hind a i x hai hax (h ▸ hij)
      have hjy : j ≠ y := fun h => hind a i y hai hay (h ▸ hij)
      exact (fin3_third_eq hxy hxz hyz hjx hjy) ▸ hbj
    have hno_two_single : ∀ b c, b ≠ a → c ≠ a → b ≠ c →
        ¬ (¬ A b x ∧ ¬ A b y ∧ ¬ A c x ∧ ¬ A c y) := by
      intro b c hba hca hbc ⟨hbx, hby, hcx, hcy⟩
      rcases hconn b c hbc with ⟨i, j, hbi, hcj, hij⟩
      have hix : i ≠ x := fun h => hbx (h ▸ hbi)
      have hiy : i ≠ y := fun h => hby (h ▸ hbi)
      have hjx : j ≠ x := fun h => hcx (h ▸ hcj)
      have hjy : j ≠ y := fun h => hcy (h ▸ hcj)
      have hiz : i = z := fin3_third_eq hxy hxz hyz hix hiy
      have hjz : j = z := fin3_third_eq hxy hxz hyz hjx hjy
      rw [hiz, hjz] at hij
      exact hind b z z (hother_z b hba) (hother_z b hba) hij
    have hno_same : ∀ b c, b ≠ a → c ≠ a → b ≠ c →
        (∀ w, w = x ∨ w = y → ¬ (A b w ∧ A c w)) := by
      intro b c hba hca hbc w hw ⟨hbw, hcw⟩
      have hbz := hother_z b hba
      have hcz := hother_z c hca
      have hnot_other : ∀ d, A d w → A d z → ∀ u, u ≠ w → u ≠ z → ¬ A d u := by
        intro d hdw hdz u huw huz hdu
        have hwz : w ≠ z := by rcases hw with rfl | rfl <;> assumption
        have hall : ∀ v : Fin 3, A d v := fun v => by
          rcases fin3_cases_three hwz (Ne.symm huw) (Ne.symm huz) (w := v) with hv | hv | hv
          · rw [hv]; exact hdw
          · rw [hv]; exact hdz
          · rw [hv]; exact hdu
        exact hnot_all d ⟨hall 0, hall 1, hall 2⟩
      rcases hconn b c hbc with ⟨i, j, hbi, hcj, hij⟩
      have hi : i = w ∨ i = z := by
        by_contra h
        push Not at h
        exact hnot_other b hbw hbz i h.1 h.2 hbi
      have hj : j = w ∨ j = z := by
        by_contra h
        push Not at h
        exact hnot_other c hcw hcz j h.1 h.2 hcj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · rw [hi, hj] at hij; exact hind b w w hbw hbw hij
      · rw [hi, hj] at hij; exact hind b w z hbw hbz hij
      · rw [hi, hj] at hij; exact hind b z w hbz hbw hij
      · rw [hi, hj] at hij; exact hind b z z hbz hbz hij
    have hno_both : ∀ b c, b ≠ a → c ≠ a → b ≠ c →
        ¬ (A b x ∧ A c y) := by
      intro b c hba hca hbc ⟨hbx, hcy⟩
      have hbz := hother_z b hba
      have hcz := hother_z c hca
      rcases hconn b c hbc with ⟨i, j, hbi, hcj, hij⟩
      rcases fin3_cases_three hxy hxz hyz (w := i) with hi | hi | hi <;>
        rcases fin3_cases_three hxy hxz hyz (w := j) with hj | hj | hj
      · rw [hi, hj] at hij; exact hind a x x hax hax hij
      · rw [hi, hj] at hij; exact hind a x y hax hay hij
      · rw [hi, hj] at hij; exact hind b x z hbx hbz hij
      · rw [hi, hj] at hij; exact hind a y x hay hax hij
      · rw [hi, hj] at hij; exact hind a y y hay hay hij
      · rw [hi, hj] at hij; exact hind c y z hcy hcz hij
      · rw [hi, hj] at hij; exact hind b z x hbz hbx hij
      · rw [hi, hj] at hij; exact hind c z y hcz hcy hij
      · rw [hi, hj] at hij; exact hind b z z hbz hbz hij
    have hthree : ∃ b c d : Fin 4, b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      fin_cases a
      · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    rcases hthree with ⟨b, c, d, hba, hca, hda, hbc, hbd, hcd⟩
    by_cases hbx : A b x
    · by_cases hcx : A c x
      · exact hno_same b c hba hca hbc x (Or.inl rfl) ⟨hbx, hcx⟩
      · by_cases hcy : A c y
        · exact hno_both b c hba hca hbc ⟨hbx, hcy⟩
        · by_cases hdx : A d x
          · exact hno_same b d hba hda hbd x (Or.inl rfl) ⟨hbx, hdx⟩
          · by_cases hdy : A d y
            · exact hno_both b d hba hda hbd ⟨hbx, hdy⟩
            · exact hno_two_single c d hca hda hcd ⟨hcx, hcy, hdx, hdy⟩
    · by_cases hby : A b y
      · by_cases hcx : A c x
        · exact hno_both c b hca hba hbc.symm ⟨hcx, hby⟩
        · by_cases hcy : A c y
          · exact hno_same b c hba hca hbc y (Or.inr rfl) ⟨hby, hcy⟩
          · by_cases hdx : A d x
            · exact hno_both d b hda hba hbd.symm ⟨hdx, hby⟩
            · by_cases hdy : A d y
              · exact hno_same b d hba hda hbd y (Or.inr rfl) ⟨hby, hdy⟩
              · exact hno_two_single c d hca hda hcd ⟨hcx, hcy, hdx, hdy⟩
      · by_cases hcx : A c x
        · by_cases hdx : A d x
          · exact hno_same c d hca hda hcd x (Or.inl rfl) ⟨hcx, hdx⟩
          · by_cases hdy : A d y
            · exact hno_both c d hca hda hcd ⟨hcx, hdy⟩
            · exact hno_two_single b d hba hda hbd ⟨hbx, hby, hdx, hdy⟩
        · by_cases hcy : A c y
          · by_cases hdx : A d x
            · exact hno_both d c hda hca hcd.symm ⟨hdx, hcy⟩
            · by_cases hdy : A d y
              · exact hno_same c d hca hda hcd y (Or.inr rfl) ⟨hcy, hdy⟩
              · exact hno_two_single b d hba hda hbd ⟨hbx, hby, hdx, hdy⟩
          · exact hno_two_single b c hba hca hbc ⟨hbx, hby, hcx, hcy⟩
  have huniq : ∀ a, ∃! i, A a i := by
    intro a
    have hb : ∃ b : Fin 4, a ≠ b := by
      fin_cases a
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases hb with ⟨b, hab⟩
    rcases hconn a b hab with ⟨i, _, hai, _, _⟩
    refine ⟨i, hai, ?_⟩
    intro j haj
    by_contra hji
    have hz : ∃ z : Fin 3, z ≠ i ∧ z ≠ j := by
      fin_cases i <;> fin_cases j <;> simp_all
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    rcases hz with ⟨z, hzi, hzj⟩
    exact hpair_contra i j z (Ne.symm hji) (Ne.symm hzi) (Ne.symm hzj) a ⟨hai, haj⟩
  choose f hf huniq' using huniq
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨a, b, hfab, hab⟩
  rcases hconn a b hab with ⟨i, j, hai, hbj, hij⟩
  have hi : i = f a := huniq' a i hai
  have hj : j = f b := huniq' b j hbj
  rw [hi, hj, hfab] at hij
  exact hind b (f b) (f b) (hf b) (hf b) hij

private lemma trace_posSemidef_mul_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (hA : @Matrix.PosSemidef n ℂ _ Complex.partialOrder _ A)
    (hB : @Matrix.PosSemidef n ℂ _ Complex.partialOrder _ B) :
    0 ≤ (A * B).trace.re := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hspec := hB.isHermitian.spectral_theorem
  let U : Matrix n n ℂ := hB.isHermitian.eigenvectorUnitary.1
  let d : n → ℝ := hB.isHermitian.eigenvalues
  have hB_eq : B = U * Matrix.diagonal (Complex.ofReal ∘ d) * U.conjTranspose := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  rw [hB_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hUAU : (U.conjTranspose * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have hmul : U.conjTranspose * (A * U * Matrix.diagonal (Complex.ofReal ∘ d)) =
      (U.conjTranspose * A * U) * Matrix.diagonal (Complex.ofReal ∘ d) := by
    simp [Matrix.mul_assoc]
  rw [hmul, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hdx : 0 ≤ d x := hB.eigenvalues_nonneg x
  have hdiag : 0 ≤ ((U.conjTranspose * A * U) x x).re :=
    (Complex.le_def.mp (hUAU.diag_nonneg (i := x))).1
  simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonneg hdiag hdx

theorem wishpool_solution : wishpool_target_prop := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  intro rho hrho _ F hF _ _ _ s hs hEq
  let l : Fin 3 → Fin 3 → ℝ := fun i j => ((Matrix.kroneckerMap (· * ·) (F i) (F j)) * rho).trace.re
  have hl : ∀ i j, 0 ≤ l i j := fun i j =>
    trace_posSemidef_mul_re_nonneg ((hF i).kronecker (hF j)) hrho
  have hsum : ∀ a b : Fin 5,
      ((Matrix.kroneckerMap (· * ·) (Finset.sum Finset.univ fun i => s a i • F i)
        (Finset.sum Finset.univ fun j => s b j • F j)) * rho).trace.re =
        routSameMapProbability s l a b := by
    intro a b
    have h1 : Matrix.kroneckerMap (· * ·) (Finset.sum Finset.univ fun i => s a i • F i)
        (Finset.sum Finset.univ fun j => s b j • F j) =
        Finset.sum Finset.univ fun i => Finset.sum Finset.univ fun j =>
          (s a i * s b j) • Matrix.kroneckerMap (· * ·) (F i) (F j) := by
      ext ⟨p, q⟩ ⟨r, t⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, Complex.ofReal_mul]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [l, routSameMapProbability]
    ring
  have hprob : ∀ a b : Fin 5, routSameMapProbability s l a b = routEquation38 a b := by
    intro a b
    rw [← hsum a b, hEq a b]
  let emb : Fin 4 → Fin 5 := fun a => ⟨a.val, by omega⟩
  have hind : ∀ a : Fin 4, ∀ i j : Fin 3,
      0 < s (emb a) i → 0 < s (emb a) j → ¬ (0 < l i j) := by
    intro a i j hsi hsj hlij
    have hzero : routSameMapProbability s l (emb a) (emb a) = 0 := by
      rw [hprob]
      fin_cases a <;> norm_num [emb, routEquation38, routEquation38Numerator]
    have hpos : 0 < routSameMapProbability s l (emb a) (emb a) := by
      dsimp [routSameMapProbability]
      have hterm : 0 < s (emb a) i * l i j * s (emb a) j := by positivity
      have hle1 : s (emb a) i * l i j * s (emb a) j ≤
          Finset.sum Finset.univ (fun j' : Fin 3 => s (emb a) i * l i j' * s (emb a) j') :=
        Finset.single_le_sum (f := fun j' : Fin 3 => s (emb a) i * l i j' * s (emb a) j')
          (fun j' _ => by have := hs.1 (emb a) i; have := hs.1 (emb a) j'; have := hl i j'; positivity)
          (Finset.mem_univ j)
      have hle2 : (Finset.sum Finset.univ fun j' : Fin 3 => s (emb a) i * l i j' * s (emb a) j') ≤
          Finset.sum Finset.univ (fun i' : Fin 3 => Finset.sum Finset.univ fun j' : Fin 3 => s (emb a) i' * l i' j' * s (emb a) j') :=
        Finset.single_le_sum (f := fun i' : Fin 3 => Finset.sum Finset.univ fun j' : Fin 3 => s (emb a) i' * l i' j' * s (emb a) j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => by have := hs.1 (emb a) i'; have := hs.1 (emb a) j'; have := hl i' j'; positivity)
          (Finset.mem_univ i)
      linarith
    linarith
  have hconn : ∀ a b : Fin 4, a ≠ b →
      ∃ i j : Fin 3, 0 < s (emb a) i ∧ 0 < s (emb b) j ∧ 0 < l i j := by
    intro a b hab
    have hpos : 0 < routSameMapProbability s l (emb a) (emb b) := by
      rw [hprob]
      fin_cases a <;> fin_cases b <;> first | contradiction | norm_num [emb, routEquation38, routEquation38Numerator]
    by_contra hnone
    push Not at hnone
    have hle : routSameMapProbability s l (emb a) (emb b) ≤ 0 := by
      dsimp [routSameMapProbability]
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      rcases eq_or_lt_of_le (hs.1 (emb a) i) with hai | hai
      · rw [← hai]; simp
      · rcases eq_or_lt_of_le (hs.1 (emb b) j) with hbj | hbj
        · rw [← hbj]; simp
        · have hl0 : l i j ≤ 0 := hnone i j hai hbj
          have hlz : l i j = 0 := le_antisymm hl0 (hl i j)
          rw [hlz]; simp
    linarith
  exact fin3_no_four_indep_connected
    (fun a i => 0 < s (emb a) i) (fun i j => 0 < l i j) hind hconn
