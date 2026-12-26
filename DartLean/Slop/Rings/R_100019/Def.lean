module

public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Framework.RingRelation

@[expose] public section

/-! # `R_100019`: a ring with zero socle and a corner with non-finitely-generated socle

`A := ∏_ℕ ℚ` and `R_100019 := [[ℤ, A], [0, A]]`, i.e. triples `(a, b, n)` with `a : ℤ`,
`b n : ℕ → ℚ`, multiplied as `[[a, n], [0, b]]`:

`(a, b, n) · (a', b', n') = (a a', b b', a n' + n b')`.

* `soc(_R R) = 0` for `R = R_100019` (`R_100019_socle_eq`), so `R` has finitely generated left
  socle.  If `s ≠ 0` lies in a minimal left ideal `I`, then `I` also contains a nonzero `t`
  with zero `A`-diagonal entry
  (`t = s` or `t = [[0,1],[0,0]]·s = (0, 0, s.b)`, using that `A` acts faithfully on itself);
  on such `t` the ring acts through `ℤ`, so `t ∈ R·(2t)` would force `2k = 1` in `ℤ`.
* For `e = E₂₂ = (0, 1, 0)`, `eRe ≅ ∏_ℕ ℚ` (`cornerEquiv`), whose socle `⊕_ℕ ℚ` is not finitely
  generated (`PiSocle.finite_support_of_fg_socle`).

This refutes `MP_7 P_99`; see `not_MP_7_P_99` in
`DartLean/Slop/RingProperties/P_99/MetaRefutations.lean`. -/

namespace DartLean

/-- The matrices `[[a, n], [0, b]]` with `a : ℤ`, `b n : ∏_ℕ ℚ`. -/
@[ext]
structure R_100019.Mat where
  a : ℤ
  b : ℕ → ℚ
  n : ℕ → ℚ

/-- `R_100019 = [[ℤ, ∏_ℕ ℚ], [0, ∏_ℕ ℚ]]`. -/
abbrev R_100019 : Type := R_100019.Mat

namespace R_100019

instance : Zero R_100019 := ⟨⟨0, 0, 0⟩⟩
instance : One R_100019 := ⟨⟨1, 1, 0⟩⟩
instance : Add R_100019 := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.n + q.n⟩⟩
instance : Neg R_100019 := ⟨fun p => ⟨-p.a, -p.b, -p.n⟩⟩
instance : Sub R_100019 := ⟨fun p q => ⟨p.a - q.a, p.b - q.b, p.n - q.n⟩⟩
instance : Mul R_100019 :=
  ⟨fun p q => ⟨p.a * q.a, p.b * q.b, fun i => (p.a : ℚ) * q.n i + p.n i * q.b i⟩⟩

@[simp] theorem zero_a : (0 : R_100019).a = 0 := rfl
@[simp] theorem zero_b : (0 : R_100019).b = 0 := rfl
@[simp] theorem zero_n : (0 : R_100019).n = 0 := rfl
@[simp] theorem one_a : (1 : R_100019).a = 1 := rfl
@[simp] theorem one_b : (1 : R_100019).b = 1 := rfl
@[simp] theorem one_n : (1 : R_100019).n = 0 := rfl
@[simp] theorem add_a (p q : R_100019) : (p + q).a = p.a + q.a := rfl
@[simp] theorem add_b (p q : R_100019) : (p + q).b = p.b + q.b := rfl
@[simp] theorem add_n (p q : R_100019) : (p + q).n = p.n + q.n := rfl
@[simp] theorem neg_a (p : R_100019) : (-p).a = -p.a := rfl
@[simp] theorem neg_b (p : R_100019) : (-p).b = -p.b := rfl
@[simp] theorem neg_n (p : R_100019) : (-p).n = -p.n := rfl
@[simp] theorem sub_a (p q : R_100019) : (p - q).a = p.a - q.a := rfl
@[simp] theorem sub_b (p q : R_100019) : (p - q).b = p.b - q.b := rfl
@[simp] theorem sub_n (p q : R_100019) : (p - q).n = p.n - q.n := rfl
@[simp] theorem mul_a (p q : R_100019) : (p * q).a = p.a * q.a := rfl
@[simp] theorem mul_b (p q : R_100019) : (p * q).b = p.b * q.b := rfl
@[simp] theorem mul_n (p q : R_100019) (i : ℕ) :
    (p * q).n i = (p.a : ℚ) * q.n i + p.n i * q.b i := rfl

instance : Ring R_100019 where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nontrivial R_100019 := ⟨0, 1, fun h => zero_ne_one (congrArg Mat.a h)⟩


/-! ### `soc(R_100019) = 0` -/

/-- A nonzero `t` with zero `A`-diagonal entry never lies in a minimal left ideal. -/
theorem not_mem_atom_of_b_eq_zero {I : Ideal R_100019} (hI : IsAtom I) {t : R_100019} (htI : t ∈ I)
    (ht0 : t ≠ 0) (htb : t.b = 0) : False := by
  set c : R_100019 := ⟨2, 0, 0⟩
  have hct : c * t = ⟨2 * t.a, 0, fun i => 2 * t.n i⟩ := by
    ext <;> simp [c, htb]
  have hctI : c * t ∈ I := I.mul_mem_left c htI
  have hct0 : c * t ≠ 0 := by
    rw [hct]
    intro h
    apply ht0
    have ha := congrArg Mat.a h
    have hn := congrArg Mat.n h
    simp only [zero_a, zero_n] at ha hn
    ext i
    · simp only [zero_a]; omega
    · simp [htb]
    · have := congrFun hn i
      simp only [zero_n, Pi.zero_apply] at this ⊢
      linarith
  have hmem : t ∈ Ideal.span {c * t} := by rw [eq_span_of_isAtom hI hctI hct0]; exact htI
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [hct] at hr
  by_cases ha : t.a = 0
  · have hn : t.n ≠ 0 := fun hn => ht0 (by ext i <;> simp [ha, htb, hn])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have h := congrArg (fun p : R_100019 => p.n i) hr
    simp only [mul_n, Pi.zero_apply, mul_zero, add_zero] at h
    have h2 : ((r.a * 2 : ℤ) : ℚ) * t.n i = 1 * t.n i := by push_cast; linarith
    have h3 : ((r.a * 2 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast; exact mul_right_cancel₀ hi (by push_cast at h2; linarith)
    have := Int.cast_injective h3
    omega
  · have h := congrArg Mat.a hr
    simp only [mul_a] at h
    have : r.a * 2 * t.a = 1 * t.a := by linarith
    have := mul_right_cancel₀ ha this
    omega

theorem not_isAtom (I : Ideal R_100019) : ¬ IsAtom I := by
  intro hI
  obtain ⟨s, hsI, hs0⟩ := (Submodule.ne_bot_iff I).mp hI.1
  by_cases hb : s.b = 0
  · exact not_mem_atom_of_b_eq_zero hI hsI hs0 hb
  · refine not_mem_atom_of_b_eq_zero hI (I.mul_mem_left ⟨0, 0, 1⟩ hsI) ?_ (by ext; simp)
    intro h
    apply hb
    funext i
    have := congrArg (fun p : R_100019 => p.n i) h
    simpa using this

end R_100019

theorem R_100019_socle_eq : Ring.socle R_100019 = ⊥ := by
  rw [socle_eq_sSup_atoms]
  exact sSup_eq_bot.mpr fun I hI => absurd hI (R_100019.not_isAtom I)

/-- **`R_100019` has finitely generated (indeed zero) left socle.** -/
theorem P_99_left_R_100019 : P_99.left R_100019 := by
  change (Ring.socle R_100019).FG
  rw [R_100019_socle_eq]
  exact Submodule.fg_bot

namespace R_100019

/-! ### The corner `E₂₂ R_100019 E₂₂ ≅ ∏_ℕ ℚ` -/

/-- `e = E₂₂`. -/
def e : R_100019 := ⟨0, 1, 0⟩

theorem he : IsIdempotentElem e := by ext <;> simp [e]

theorem corner_val_eq (r : he.Corner) : r.val = ⟨0, r.val.b, 0⟩ := by
  obtain ⟨s, hs⟩ := r.property
  change e * s * e = r.val at hs
  rw [← hs]
  ext <;> simp [e]

/-- `∏_ℕ ℚ ≅ E₂₂ R_100019 E₂₂`. -/
def cornerEquiv : (ℕ → ℚ) ≃+* he.Corner where
  toFun b := ⟨⟨0, b, 0⟩, ⟨⟨0, b, 0⟩, by ext <;> simp [e]⟩⟩
  invFun r := r.val.b
  left_inv _ := rfl
  right_inv r := Subtype.ext (corner_val_eq r).symm
  map_mul' b b' := Subtype.ext (show (⟨0, b * b', 0⟩ : R_100019) = ⟨0, b, 0⟩ * ⟨0, b', 0⟩ by
    ext <;> simp)
  map_add' b b' := Subtype.ext (show (⟨0, b + b', 0⟩ : R_100019) = ⟨0, b, 0⟩ + ⟨0, b', 0⟩ by
    ext <;> simp)

theorem cornerOf : CornerOf (ℕ → ℚ) R_100019 := ⟨e, he, ⟨cornerEquiv⟩⟩

/-- **`∏_ℕ ℚ` does not have finitely generated socle**: its socle is `⊕_ℕ ℚ`. -/
theorem not_P_99_pi : ¬ P_99.left (ℕ → ℚ) := fun h => by
  have hfin := PiSocle.finite_support_of_fg_socle (R := fun _ : ℕ => ℚ) h
  have huniv : {i : ℕ | Ring.socle ℚ ≠ ⊥} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [(socle_eq_top_iff_isSemisimpleRing ℚ).2 inferInstance]
    exact top_ne_bot
  rw [huniv] at hfin
  exact Set.infinite_univ (α := ℕ) hfin

end R_100019

end DartLean
