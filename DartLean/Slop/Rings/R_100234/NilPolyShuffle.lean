module

public import DartLean.Slop.Rings.R_100234.NilPolyWords

@[expose] public section

/-!
# Letter shuffles of words

Smoktunowicz's Theorem 6 (J. Algebra **233** (2000) 427–436) says that her operators `R_i` act,
after a permutation of letter positions, as the identity on a prefix of `s_i` letters.  Instead
of permutations of `Fin m` we use **shuffles**: injective, length- and content-preserving maps
`π` on words, acting linearly on `K⟨x, y, z⟩` by `P_π (w) = π w`.  Such a `P_π` is injective and
fixes every position-symmetric form `W n` (`Shuffle.P_W`).

Two constructions suffice:

* `Shuffle.pair`: from shuffles `π₁, π₂`, the shuffle `U₁U₂V₁V₂ ↦ π₁(U₁V₁) π₂(U₂V₂)`
  (lengths `a₁, a₂, b₁, b₂`);
* `Shuffle.rot`: from a shuffle `π₀`, the shuffle `U V Z ↦ Z π₀(U V)` (lengths `a, b, c`),

each with the bilinear extension of its defining identity to homogeneous elements.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA

variable {K : Type*} [Field K]

theorem dr_dr (a c : ℕ) (w : Wd) : dr c (dr a w) = dr (a + c) w := by
  apply FreeMonoid.ext
  simp [dr, List.drop_drop]

theorem length_tk' (p : ℕ) (w : Wd) : (tk p w).toList.length = min p w.toList.length := by
  simp [tk]

/-- Four-piece reconstruction of a word. -/
theorem four_pieces (a1 a2 b1 : ℕ) (w : Wd) :
    w = tk a1 w * tk a2 (dr a1 w) * tk b1 (dr (a1 + a2) w) * dr (a1 + a2 + b1) w := by
  conv_lhs => rw [← tk_mul_dr a1 w]
  conv_lhs => rw [← tk_mul_dr a2 (dr a1 w)]
  rw [dr_dr]
  conv_lhs => rw [← tk_mul_dr b1 (dr (a1 + a2) w)]
  rw [dr_dr]
  simp only [mul_assoc]

/-- A letter shuffle: an injective map on words preserving length and content. -/
structure Shuffle where
  π : Wd → Wd
  inj : Function.Injective π
  len : ∀ w, (π w).toList.length = w.toList.length
  cnt_eq : ∀ w, cnt (π w) = cnt w

namespace Shuffle

/-- The identity shuffle. -/
def id : Shuffle := ⟨fun w => w, fun _ _ h => h, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem id_π (w : Wd) : id.π w = w := rfl

/-- The linear action of a shuffle. -/
noncomputable def P (K : Type*) [Field K] (s : Shuffle) : FA K (Fin 3) →ₗ[K] FA K (Fin 3) :=
  mapDomainLinearMap K K s.π

@[simp] theorem P_ofW (s : Shuffle) (w : Wd) : s.P K (ofW w) = ofW (s.π w) := by
  simp [P, ofW]

@[simp] theorem P_id (x : FA K (Fin 3)) : id.P K x = x := by
  ext w
  simp [P, id]

theorem P_injective (s : Shuffle) : Function.Injective (s.P K) := by
  intro x y h
  have h' : x.coeff.mapDomain s.π = y.coeff.mapDomain s.π := by
    have := congrArg MonoidAlgebra.coeff h
    simpa [P] using this
  have := Finsupp.mapDomain_injective s.inj h'
  exact MonoidAlgebra.coeff_injective this

theorem isHomog_P (s : Shuffle) {m : ℕ} {x : FA K (Fin 3)} (hx : IsHomog x m) :
    IsHomog (s.P K x) m := by
  refine IsHomog.induction hx (P := fun z => IsHomog (s.P K z) m) ?_ ?_ ?_
  · simpa using isHomog_zero (K := K) (σ := Fin 3) m
  · intro a b ha hb; rw [map_add]; exact isHomog_add ha hb
  · intro w c hw
    rw [map_smul, P_ofW]
    refine isHomog_smul c ?_
    have := isHomog_ofW (K := K) (s.π w)
    rwa [s.len, hw] at this

/-- **A shuffle fixes every position-symmetric form.** -/
theorem P_W (s : Shuffle) (n : Fin 3 → ℤ) : s.P K (W K n) = W K n := by
  classical
  simp only [W, map_sum, P_ofW]
  rw [← Finset.sum_image (f := fun w => (ofW w : FA K (Fin 3))) (fun x _ y _ h => s.inj h)]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_wordsOf, s.cnt_eq]; exact mem_wordsOf.mp hv
  · rw [Finset.card_image_of_injective _ s.inj]

/-! ### The pair shuffle -/

/-- The underlying map of `pair`. -/
def pairFun (a1 b1 a2 b2 : ℕ) (s1 s2 : Shuffle) (w : Wd) : Wd :=
  if w.toList.length = a1 + a2 + b1 + b2 then
    s1.π (tk a1 w * tk b1 (dr (a1 + a2) w)) * s2.π (tk a2 (dr a1 w) * dr (a1 + a2 + b1) w)
  else w

theorem pairFun_len (a1 b1 a2 b2 : ℕ) (s1 s2 : Shuffle) (w : Wd) :
    (pairFun a1 b1 a2 b2 s1 s2 w).toList.length = w.toList.length := by
  unfold pairFun
  split_ifs with h
  · simp only [length_mul, s1.len, s2.len, length_tk', length_dr]
    omega
  · rfl

theorem pairFun_cnt (a1 b1 a2 b2 : ℕ) (s1 s2 : Shuffle) (w : Wd) :
    cnt (pairFun a1 b1 a2 b2 s1 s2 w) = cnt w := by
  unfold pairFun
  split_ifs with h
  · rw [cnt_mul, s1.cnt_eq, s2.cnt_eq, cnt_mul, cnt_mul]
    conv_rhs => rw [four_pieces a1 a2 b1 w]
    simp only [cnt_mul]; abel
  · rfl

theorem pairFun_inj (a1 b1 a2 b2 : ℕ) (s1 s2 : Shuffle) :
    Function.Injective (pairFun a1 b1 a2 b2 s1 s2) := by
  intro w w' h
  have hl := congrArg (fun w : Wd => w.toList.length) h
  rw [pairFun_len, pairFun_len] at hl
  by_cases hw : w.toList.length = a1 + a2 + b1 + b2
  · have hw' : w'.toList.length = a1 + a2 + b1 + b2 := hl ▸ hw
    simp only [pairFun, hw, hw', ↓reduceIte] at h
    have hx : (s1.π (tk a1 w * tk b1 (dr (a1 + a2) w))).toList.length = a1 + b1 := by
      simp only [s1.len, length_mul, length_tk', length_dr]; omega
    have hx' : (s1.π (tk a1 w' * tk b1 (dr (a1 + a2) w'))).toList.length = a1 + b1 := by
      simp only [s1.len, length_mul, length_tk', length_dr]; omega
    have e1 := congrArg (tk (a1 + b1)) h
    have e2 := congrArg (dr (a1 + b1)) h
    rw [tk_mul hx, tk_mul hx'] at e1
    rw [dr_mul hx, dr_mul hx'] at e2
    have e1' := s1.inj e1
    have e2' := s2.inj e2
    have p1 : (tk a1 w).toList.length = a1 := length_tk (by omega)
    have p1' : (tk a1 w').toList.length = a1 := length_tk (by omega)
    have p2 : (tk a2 (dr a1 w)).toList.length = a2 := length_tk (by rw [length_dr]; omega)
    have p2' : (tk a2 (dr a1 w')).toList.length = a2 := length_tk (by rw [length_dr]; omega)
    have q1 := congrArg (tk a1) e1'
    have q2 := congrArg (dr a1) e1'
    have q3 := congrArg (tk a2) e2'
    have q4 := congrArg (dr a2) e2'
    rw [tk_mul p1, tk_mul p1'] at q1
    rw [dr_mul p1, dr_mul p1'] at q2
    rw [tk_mul p2, tk_mul p2'] at q3
    rw [dr_mul p2, dr_mul p2'] at q4
    rw [four_pieces a1 a2 b1 w, four_pieces a1 a2 b1 w', q1, q2, q3, q4]
  · have hw' : ¬ w'.toList.length = a1 + a2 + b1 + b2 := hl ▸ hw
    simpa only [pairFun, hw, hw', ↓reduceIte] using h

/-- **The pair shuffle** `U₁U₂V₁V₂ ↦ π₁(U₁V₁) π₂(U₂V₂)`. -/
def pair (a1 b1 a2 b2 : ℕ) (s1 s2 : Shuffle) : Shuffle :=
  ⟨pairFun a1 b1 a2 b2 s1 s2, pairFun_inj a1 b1 a2 b2 s1 s2, pairFun_len a1 b1 a2 b2 s1 s2, pairFun_cnt a1 b1 a2 b2 s1 s2⟩

theorem pair_π_mul {a1 b1 a2 b2 : ℕ} (s1 s2 : Shuffle) {U1 U2 V1 V2 : Wd}
    (h1 : U1.toList.length = a1) (h2 : U2.toList.length = a2) (h3 : V1.toList.length = b1) (h4 : V2.toList.length = b2) :
    (pair a1 b1 a2 b2 s1 s2).π (U1 * U2 * V1 * V2) = s1.π (U1 * V1) * s2.π (U2 * V2) := by
  have hl : (U1 * U2 * V1 * V2).toList.length = a1 + a2 + b1 + b2 := by
    simp only [length_mul]; omega
  simp only [pair, pairFun, hl, ↓reduceIte]
  have e1 : tk a1 (U1 * U2 * V1 * V2) = U1 := by
    rw [mul_assoc, mul_assoc]; exact tk_mul h1
  have e2 : dr a1 (U1 * U2 * V1 * V2) = U2 * V1 * V2 := by
    rw [mul_assoc, mul_assoc, dr_mul h1, mul_assoc]
  have e3 : dr (a1 + a2) (U1 * U2 * V1 * V2) = V1 * V2 := by
    rw [← dr_dr, e2, mul_assoc, dr_mul h2]
  have e4 : dr (a1 + a2 + b1) (U1 * U2 * V1 * V2) = V2 := by
    rw [← dr_dr, e3, dr_mul h3]
  rw [e1, e3, e4, e2, tk_mul h3, mul_assoc, tk_mul h2]

/-- Bilinear form of `pair_π_mul`. -/
theorem P_pair {a1 b1 a2 b2 : ℕ} (s1 s2 : Shuffle) {U1 U2 : Wd}
    (h1 : U1.toList.length = a1) (h2 : U2.toList.length = a2) {y1 y2 : FA K (Fin 3)}
    (hy1 : IsHomog y1 b1) (hy2 : IsHomog y2 b2) :
    (pair a1 b1 a2 b2 s1 s2).P K (ofW U1 * ofW U2 * y1 * y2) =
      s1.P K (ofW U1 * y1) * s2.P K (ofW U2 * y2) := by
  refine IsHomog.induction hy1
    (P := fun z => (pair a1 b1 a2 b2 s1 s2).P K (ofW U1 * ofW U2 * z * y2) =
      s1.P K (ofW U1 * z) * s2.P K (ofW U2 * y2)) (by simp) ?_ ?_
  · intro a b ha hb
    simp only [mul_add, add_mul, map_add, ha, hb]
  · intro V1 c hV1
    refine IsHomog.induction hy2
      (P := fun z => (pair a1 b1 a2 b2 s1 s2).P K (ofW U1 * ofW U2 * (c • ofW V1) * z) =
        s1.P K (ofW U1 * (c • ofW V1)) * s2.P K (ofW U2 * z)) (by simp) ?_ ?_
    · intro a b ha hb
      simp only [mul_add, map_add, ha, hb]
    · intro V2 d hV2
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, ofW_mul, P_ofW,
        pair_π_mul s1 s2 h1 h2 hV1 hV2]

/-! ### The rotation shuffle -/

/-- The underlying map of `rot`. -/
def rotFun (a b c : ℕ) (s0 : Shuffle) (w : Wd) : Wd :=
  if w.toList.length = a + b + c then dr (a + b) w * s0.π (tk (a + b) w) else w

theorem rotFun_len (a b c : ℕ) (s0 : Shuffle) (w : Wd) :
    (rotFun a b c s0 w).toList.length = w.toList.length := by
  unfold rotFun
  split_ifs with h
  · simp only [length_mul, s0.len, length_tk', length_dr]; omega
  · rfl

theorem rotFun_cnt (a b c : ℕ) (s0 : Shuffle) (w : Wd) :
    cnt (rotFun a b c s0 w) = cnt w := by
  unfold rotFun
  split_ifs with h
  · rw [cnt_mul, s0.cnt_eq]
    conv_rhs => rw [← tk_mul_dr (a + b) w]
    rw [cnt_mul]; abel
  · rfl

theorem rotFun_inj (a b c : ℕ) (s0 : Shuffle) : Function.Injective (rotFun a b c s0) := by
  intro w w' h
  have hl := congrArg (fun w : Wd => w.toList.length) h
  rw [rotFun_len, rotFun_len] at hl
  by_cases hw : w.toList.length = a + b + c
  · have hw' : w'.toList.length = a + b + c := hl ▸ hw
    simp only [rotFun, hw, hw', ↓reduceIte] at h
    have hx : (dr (a + b) w).toList.length = c := by rw [length_dr]; omega
    have hx' : (dr (a + b) w').toList.length = c := by rw [length_dr]; omega
    have e1 := congrArg (tk c) h
    have e2 := congrArg (dr c) h
    rw [tk_mul hx, tk_mul hx'] at e1
    rw [dr_mul hx, dr_mul hx'] at e2
    rw [← tk_mul_dr (a + b) w, ← tk_mul_dr (a + b) w', s0.inj e2, e1]
  · have hw' : ¬ w'.toList.length = a + b + c := hl ▸ hw
    simpa only [rotFun, hw, hw', ↓reduceIte] using h

/-- **The rotation shuffle** `U V Z ↦ Z π₀(U V)`. -/
def rot (a b c : ℕ) (s0 : Shuffle) : Shuffle :=
  ⟨rotFun a b c s0, rotFun_inj a b c s0, rotFun_len a b c s0, rotFun_cnt a b c s0⟩

theorem rot_π_mul {a b c : ℕ} (s0 : Shuffle) {U V Z : Wd}
    (h1 : U.toList.length = a) (h2 : V.toList.length = b) (h3 : Z.toList.length = c) :
    (rot a b c s0).π (U * V * Z) = Z * s0.π (U * V) := by
  have hUV : (U * V).toList.length = a + b := by simp only [length_mul]; omega
  have hl : (U * V * Z).toList.length = a + b + c := by simp only [length_mul]; omega
  simp only [rot, rotFun, hl, ↓reduceIte, dr_mul hUV, tk_mul hUV]

/-- Bilinear form of `rot_π_mul`. -/
theorem P_rot {a b c : ℕ} (s0 : Shuffle) {U : Wd} (h1 : U.toList.length = a)
    {y z : FA K (Fin 3)} (hy : IsHomog y b) (hz : IsHomog z c) :
    (rot a b c s0).P K (ofW U * y * z) = z * s0.P K (ofW U * y) := by
  refine IsHomog.induction hy
    (P := fun t => (rot a b c s0).P K (ofW U * t * z) = z * s0.P K (ofW U * t))
    (by simp) ?_ ?_
  · intro a b ha hb
    simp only [mul_add, add_mul, map_add, ha, hb]
  · intro V e hV
    refine IsHomog.induction hz
      (P := fun t => (rot a b c s0).P K (ofW U * (e • ofW V) * t) =
        t * s0.P K (ofW U * (e • ofW V))) (by simp) ?_ ?_
    · intro a b ha hb
      simp only [mul_add, add_mul, map_add, ha, hb]
    · intro Z d hZ
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, ofW_mul, P_ofW,
        rot_π_mul s0 h1 hV hZ]
      rw [smul_comm]

end Shuffle

end R_100234

end DartLean
