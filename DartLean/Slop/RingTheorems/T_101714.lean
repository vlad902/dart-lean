module

public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingTheorems.T_101477.FiniteDetectors
public import DartLean.Slop.RingTheorems.T_100105
public import DartLean.Slop.PI.PIVRing

@[expose] public section

/-! # Strongly π-regular, von Neumann regular Baer rings are V-rings

For a prime quotient, a countable orthogonal family of nonzero idempotents lifts to the
regular ring. Primeness lets us connect consecutive lifted idempotents with arrows having
nonzero initial products. The Baer property realizes two alternating matchings as elements
of the ring. Their sum contradicts strong π-regularity. Consequently the prime factors are
semisimple, including the annihilator quotients of simple modules, which gives the V-ring
property by Goodearl, *Von Neumann Regular Rings* (1979), Proposition 6.18. The opposite ring
gives the other side. No published source for the full implication was found.
-/

section

/-! ## Simultaneous matchings in regular Baer rings

Two Baer annihilators encode the target graph and the coordinate slice. Regularity splits
each of them together with the summand supported away from the sources. The difference
of the resulting projections interpolates the prescribed arrows.
-/

namespace DartLean
namespace BaerRegularShift

variable {R : Type*} [Ring R]

private theorem exists_projection (hreg : IsVonNeumannRegular R) (h7 : P_7 R)
    {A B : Set R} (hdis : Disjoint (leftAnnihilator A) (leftAnnihilator B)) :
    ∃ p : R, (∀ x ∈ leftAnnihilator A, x * p = x) ∧
      (∀ x ∈ leftAnnihilator B, x * p = 0) := by
  let L := leftAnnihilator A
  let K := leftAnnihilator B
  obtain ⟨e, _, he⟩ := (P7.isCompl_iff_eq_span L).mp (h7 A)
  obtain ⟨f, _, hf⟩ := (P7.isCompl_iff_eq_span K).mp (h7 B)
  have hfg : (L ⊔ K).FG := by
    rw [he, hf]
    exact (Submodule.fg_span_singleton e).sup (Submodule.fg_span_singleton f)
  obtain ⟨C, hC⟩ := CleanContinuous.exists_isCompl_of_fg hreg hfg
  have hc : IsCompl L (K ⊔ C) := Disjoint.isCompl_sup_right_of_isCompl_sup_left hdis hC
  let q := L.projection (K ⊔ C) hc
  have hq (x : R) : q x = x * q 1 := by simpa [smul_eq_mul] using q.map_smul x (1 : R)
  exact ⟨q 1, fun x hx => (hq x).symm.trans (Submodule.projection_apply_left hc ⟨x, hx⟩),
    fun x hx => (hq x).symm.trans (Submodule.projection_apply_right hc ⟨x, Submodule.mem_sup_left hx⟩)⟩

/-- After adjoining the unused support `z`, graph projections interpolate an arbitrary matching
of orthogonal idempotents. -/
theorem exists_match (hreg : IsVonNeumannRegular R) (h7 : P_7 R)
    {e : ℕ → R} (he : OrthogonalIdempotents e) {z : R}
    (hez : ∀ i, e i * z = 0)
    (hdetect : ∀ w : R, w * z = 0 → (∀ i, w * e i = 0) → w = 0)
    (s t : ℕ ↪ ℕ) (hst : ∀ i j, s i ≠ t j)
    (x : ℕ → R) (hsx : ∀ i, e (s i) * x i = x i) (hxt : ∀ i, x i * e (t i) = x i) :
    ∃ a : R, (∀ i, e (s i) * a = x i) ∧ (∀ j ∉ Set.range s, e j * a = 0) := by
  let U : Set R := e '' (Set.range s ∪ Set.range t)ᶜ
  let A : Set R := insert z (Set.range (fun i => e (t i) - x i) ∪ U)
  let B : Set R := insert z (Set.range (e ∘ t) ∪ U)
  let C : Set R := Set.range (e ∘ s)
  have ha (w : R) (hw : w ∈ leftAnnihilator C) (i : ℕ) : w * x i = 0 := by
    have hh : w * e (s i) = 0 := hw _ ⟨i, rfl⟩
    rw [← hsx i, ← mul_assoc, hh, zero_mul]
  have hdisA : Disjoint (leftAnnihilator A) (leftAnnihilator C) := by
    rw [disjoint_iff_inf_le]
    rintro w ⟨hwA, hwC⟩
    apply Ideal.mem_bot.mpr
    refine hdetect w (hwA _ (Set.mem_insert _ _)) fun i => ?_
    by_cases hs : i ∈ Set.range s
    · obtain ⟨j, rfl⟩ := hs
      exact hwC _ ⟨j, rfl⟩
    by_cases ht : i ∈ Set.range t
    · obtain ⟨j, rfl⟩ := ht
      have hh := hwA (e (t j) - x j) (Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩))
      simpa only [mul_sub, ha w hwC j, sub_zero] using hh
    · exact hwA _ (Set.mem_insert_of_mem _ (Or.inr ⟨i, fun h => h.elim hs ht, rfl⟩))
  have hdisB : Disjoint (leftAnnihilator B) (leftAnnihilator C) := by
    rw [disjoint_iff_inf_le]
    rintro w ⟨hwB, hwC⟩
    apply Ideal.mem_bot.mpr
    refine hdetect w (hwB _ (Set.mem_insert _ _)) fun i => ?_
    by_cases hs : i ∈ Set.range s
    · obtain ⟨j, rfl⟩ := hs
      exact hwC _ ⟨j, rfl⟩
    by_cases ht : i ∈ Set.range t
    · obtain ⟨j, rfl⟩ := ht
      exact hwB _ (Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩))
    · exact hwB _ (Set.mem_insert_of_mem _ (Or.inr ⟨i, fun h => h.elim hs ht, rfl⟩))
  obtain ⟨p, hp, hpC⟩ := exists_projection hreg h7 hdisA
  obtain ⟨q, hq, hqC⟩ := exists_projection hreg h7 hdisB
  refine ⟨p - q, fun i => ?_, fun j hj => ?_⟩
  · have hxC : x i ∈ leftAnnihilator C := by
      rintro _ ⟨j, rfl⟩
      change x i * e (s j) = 0
      rw [← hxt i, mul_assoc, he.ortho (hst j i).symm, mul_zero]
    have hxe (j : ℕ) (hj : t i ≠ j) : x i * e j = 0 := by
      rw [← hxt i, mul_assoc, he.ortho hj, mul_zero]
    have hfB : e (s i) ∈ leftAnnihilator B := by
      rintro _ (rfl | (⟨j, rfl⟩ | ⟨j, hj, rfl⟩))
      · exact hez _
      · exact he.ortho (hst i j)
      · exact he.ortho (fun h => hj (Or.inl ⟨i, h⟩))
    have hfA : e (s i) + x i ∈ leftAnnihilator A := by
      rintro w (hw | (⟨j, rfl⟩ | ⟨j, hj, rfl⟩))
      · change w = z at hw
        subst w
        have hxz : x i * z = 0 := by rw [← hxt i, mul_assoc, hez, mul_zero]
        rw [add_mul, hez, hxz, add_zero]
      · rw [mul_sub, add_mul, add_mul, he.ortho (hst i j), zero_add]
        have hxx : x i * x j = 0 := ha _ hxC j
        rw [hxx, add_zero]
        by_cases hij : i = j
        · subst j
          rw [hxt, hsx, sub_self]
        · rw [hxe _ (fun h => hij (t.injective h))]
          have hfx : e (s i) * x j = 0 := by
            rw [← hsx j, ← mul_assoc, he.ortho (fun h => hij (s.injective h)), zero_mul]
          rw [hfx, sub_self]
      · rw [add_mul, he.ortho (fun h => hj (Or.inl ⟨i, h⟩)),
          hxe j (fun h => hj (Or.inr ⟨i, h⟩)), add_zero]
    have h := hp _ hfA
    rw [add_mul, hpC _ hxC, add_zero] at h
    rw [mul_sub, h, hq _ hfB]
    abel
  · have hjC : e j ∈ leftAnnihilator C := by
      rintro _ ⟨i, rfl⟩
      exact he.ortho fun h => hj ⟨i, h.symm⟩
    rw [mul_sub, hpC _ hjC, hqC _ hjC, sub_self]

end BaerRegularShift
end DartLean

end

section

/-! ## Prime factors of strongly π-regular, von Neumann regular Baer rings

An infinite family of orthogonal idempotents in a prime factor gives a chain of arrows with
nonvanishing initial products. The lifted arrows can be glued as two alternating matchings.
The shift contradicts stabilization of the left annihilators of its powers.
-/

namespace DartLean
namespace BaerRegularShift

universe u

variable {R S : Type u} [Ring R] [Ring S]

private theorem exists_arrows (φ : R →+* S) (hφ : Function.Surjective φ) (hprime : P_9 S)
    {e : ℕ → R} (he : OrthogonalIdempotents e) (hene : ∀ i, φ (e i) ≠ 0) :
    ∃ (x p : ℕ → R), p 0 = e 0 ∧ (∀ n, p (n + 1) = x n * p n) ∧
      (∀ n, e (n + 1) * x n = x n) ∧ (∀ n, x n * e n = x n) ∧ ∀ n, p n ≠ 0 := by
  have step (n : ℕ) (p : R) (hp : φ p ≠ 0) (hep : e n * p = p) :
      ∃ (r : R), φ (e (n + 1) * r * p) ≠ 0 := by
    by_contra! h
    apply (hprime (φ (e (n + 1))) (φ p) fun r => ?_).elim (hene _) hp
    obtain ⟨r, rfl⟩ := hφ r
    simpa only [map_mul] using h r
  classical
  let D (n : ℕ) := {p : R // φ p ≠ 0 ∧ e n * p = p}
  let choice (n : ℕ) (p : D n) := (step n p.val p.property.1 p.property.2).choose
  let arrow (n : ℕ) (p : D n) : R := e (n + 1) * choice n p * e n
  have hleft (n : ℕ) (p : D n) : e (n + 1) * arrow n p = arrow n p := by
    simp only [arrow, ← mul_assoc, (he.idem (n + 1)).eq]
  let p : (n : ℕ) → D n := fun n => Nat.rec ⟨e 0, hene 0, (he.idem 0).eq⟩
    (fun i pi => ⟨arrow i pi * pi.val, by
      rw [show arrow i pi * pi.val = e (i + 1) * choice i pi * pi.val by
        change (e (i + 1) * choice i pi * e i) * pi.val = _
        rw [mul_assoc (e (i + 1) * choice i pi), pi.property.2]]
      exact (step i pi.val pi.property.1 pi.property.2).choose_spec,
      by rw [← mul_assoc, hleft]⟩) n
  refine ⟨fun n => arrow n (p n), fun n => (p n).val, rfl, fun _ => rfl,
    fun n => hleft n (p n), ?_, fun n h => (p n).property.1 (by
      change (p n).val = 0 at h
      rw [h, map_zero])⟩
  intro n
  change (e (n + 1) * choice n (p n) * e n) * e n = _
  rw [mul_assoc, (he.idem n).eq]

private theorem exists_shift (hreg : IsVonNeumannRegular R) (h7 : P_7 R)
    {e x p : ℕ → R} (he : OrthogonalIdempotents e) (hp0 : p 0 = e 0)
    (hp : ∀ n, p (n + 1) = x n * p n)
    (hex : ∀ n, e (n + 1) * x n = x n) (hxe : ∀ n, x n * e n = x n)
    (hpne : ∀ n, p n ≠ 0) :
    ∃ a : R, ∀ n, ∃ d : R, d * a ^ n ≠ 0 ∧ d * a ^ (n + 1) = 0 := by
  obtain ⟨z, hz, hzspan⟩ := (P7.isCompl_iff_eq_span _).mp (h7 (Set.range e))
  have hzE (i : ℕ) : z * e i = 0 := by
    have hzmem : z ∈ leftAnnihilator (Set.range e) := hzspan ▸ Ideal.mem_span_singleton_self z
    exact hzmem _ ⟨i, rfl⟩
  let g := 1 - z
  have hg (i : ℕ) : g * e i = e i := by simp [g, sub_mul, hzE]
  let E (i : ℕ) := e i * g
  let X (i : ℕ) := x i * g
  have hgX (i : ℕ) : g * x i = x i := by rw [← hex i, ← mul_assoc, hg]
  have hE : OrthogonalIdempotents E := by
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · change e i * g * (e i * g) = e i * g
      rw [mul_assoc, ← mul_assoc g, hg, ← mul_assoc, (he.idem i).eq]
    · change e i * g * (e j * g) = 0
      rw [mul_assoc, ← mul_assoc g, hg, ← mul_assoc, he.ortho h, zero_mul]
  have hEz (i : ℕ) : E i * z = 0 := by
    simp [E, g, mul_assoc, sub_mul, hz.eq]
  have hdetect (w : R) (hwz : w * z = 0) (hw : ∀ i, w * E i = 0) : w = 0 := by
    have hmem : w ∈ leftAnnihilator (Set.range e) := by
      rintro _ ⟨i, rfl⟩
      have hh := congrArg (· * e i) (hw i)
      simpa only [E, mul_assoc, hg, (he.idem i).eq, zero_mul] using hh
    rw [hzspan, Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, rfl⟩ := hmem
    simpa only [mul_assoc, hz.eq] using hwz
  have hEX (n : ℕ) : E (n + 1) * X n = X n := by
    change e (n + 1) * g * (x n * g) = x n * g
    rw [mul_assoc (e (n + 1)), ← mul_assoc g, hgX, ← mul_assoc, hex]
  have hXE (n : ℕ) : X n * E n = X n := by
    change x n * g * (e n * g) = x n * g
    rw [mul_assoc (x n), ← mul_assoc g, hg, ← mul_assoc, hxe]
  let s₁ : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun _ _ h => by dsimp at h; omega⟩
  let t₁ : ℕ ↪ ℕ := ⟨fun i => 2 * i, fun _ _ h => by dsimp at h; omega⟩
  let s₂ : ℕ ↪ ℕ := ⟨fun i => 2 * i + 2, fun _ _ h => by dsimp at h; omega⟩
  let t₂ : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun _ _ h => by dsimp at h; omega⟩
  obtain ⟨a₁, ha₁, ha₁z⟩ := exists_match hreg h7 hE hEz hdetect s₁ t₁
    (fun i j => by change 2 * i + 1 ≠ 2 * j; omega)
    (fun i => X (2 * i)) (fun i => hEX _) (fun i => hXE _)
  obtain ⟨a₂, ha₂, ha₂z⟩ := exists_match hreg h7 hE hEz hdetect s₂ t₂
    (fun i j => by change 2 * i + 2 ≠ 2 * j + 1; omega)
    (fun i => X (2 * i + 1)) (fun i => hEX _) (fun i => hXE _)
  set a := a₁ + a₂ with haDef
  have ha (n : ℕ) : E (n + 1) * a = X n := by
    rw [haDef, mul_add]
    by_cases h : n % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
      have hz := ha₂z (2 * i + 1) (by rintro ⟨j, hj⟩; change 2 * j + 2 = 2 * i + 1 at hj; omega)
      exact (congrArg₂ (· + ·) (ha₁ i) hz).trans (add_zero _)
    · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 1 := ⟨n / 2, by omega⟩
      have hz := ha₁z (2 * i + 1 + 1) (by rintro ⟨j, hj⟩; change 2 * j + 1 = 2 * i + 1 + 1 at hj; omega)
      exact (congrArg₂ (· + ·) hz (ha₂ i)).trans (zero_add _)
  have ha0 : E 0 * a = 0 := by
    rw [haDef, mul_add, ha₁z 0 (by rintro ⟨j, hj⟩; change 2 * j + 1 = 0 at hj; omega),
      ha₂z 0 (by rintro ⟨j, hj⟩; change 2 * j + 2 = 0 at hj; omega), add_zero]
  have hgp (n : ℕ) : g * p n = p n := by
    cases n with
    | zero => rw [hp0, hg]
    | succ k => rw [hp, ← mul_assoc, hgX]
  have hl (n : ℕ) : p n * e 0 = p n := by
    induction n with
    | zero => rw [hp0, (he.idem 0).eq]
    | succ n ih => rw [hp, mul_assoc, ih]
  have hpow (n : ℕ) : E n * a ^ n = p n * g ∧ E n * a ^ (n + 1) = 0 := by
    induction n with
    | zero => exact ⟨by simp [E, hp0], by rwa [pow_one]⟩
    | succ n ih =>
      have step (k : ℕ) : E (n + 1) * a ^ (k + 1) = X n * (E n * a ^ k) := by
        rw [pow_succ', ← mul_assoc, ha, ← mul_assoc, hXE]
      exact ⟨by
        rw [step n, ih.1]
        change (x n * g) * (p n * g) = p (n + 1) * g
        rw [← mul_assoc, mul_assoc (x n) g, hgp, hp],
        by rw [step (n + 1), ih.2, mul_zero]⟩
  refine ⟨a, fun n => ⟨E n, fun h => hpne n ?_, (hpow n).2⟩⟩
  have hh := congrArg (· * e 0) ((hpow n).1.symm.trans h)
  simpa only [mul_assoc, hg, hl, zero_mul] using hh

/-- All prime factors of a strongly π-regular, von Neumann regular Baer ring are semisimple. -/
theorem semisimple_of_surjective_prime (hreg : IsVonNeumannRegular R) (h7 : P_7 R)
    (h45 : P_45 R) (φ : R →+* S) (hφ : Function.Surjective φ) (hp : P_9 S) :
    IsSemisimpleRing S := by
  have hregS : IsVonNeumannRegular S := by
    intro x
    obtain ⟨r, rfl⟩ := hφ x
    obtain ⟨y, hy⟩ := hreg r
    exact ⟨φ y, by simpa only [map_mul] using congrArg φ hy⟩
  apply OrthLift.isSemisimpleRing_of_orthogonallyFinite hregS
  rintro ⟨c, hc, hc0⟩
  obtain ⟨e, he, hφe⟩ := OrthLift.exists_orthogonal_lift hreg φ hφ hc
  obtain ⟨x, p, hp0, hpr, hex, hxe, hpne⟩ := exists_arrows φ hφ hp he (fun n => hφe n ▸ hc0 n)
  obtain ⟨a, ha⟩ := exists_shift hreg h7 he hp0 hpr hex hxe hpne
  obtain ⟨n, b, _, hb⟩ := h45 a
  obtain ⟨d, hdn, hds⟩ := ha n
  exact hdn (by rw [hb, ← mul_assoc, hds, zero_mul])

end BaerRegularShift
end DartLean

end

section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

private theorem left_v (h7 : P_7 R) (h14 : P_14 R) (h45 : P_45 R) : P_75.left R := by
  apply PIVRing.P_75_left_of_semisimple_annihilator_quotients h14
  intro J hJ
  let _ : IsSimpleModule R (R ⧸ J) := isSimpleModule_iff_isCoatom.mpr hJ.out
  exact BaerRegularShift.semisimple_of_surjective_prime h14 h7 h45
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    (P_9_of_P_74_left (FiniteSocleDetectors.quotient_annihilator_primitive (M := R ⧸ J)))

/-- A strongly π-regular, von Neumann regular Baer ring is a V-ring on both sides. -/
@[dart_ring_theorem]
theorem T_101714 : P_7 R ∧ P_14 R ∧ P_45 R → P_75.left R ∧ P_75.right R :=
  fun ⟨h7, h14, h45⟩ =>
    ⟨left_v h7 h14 h45, left_v (P_7.symmetric h7) (P_14.symmetric h14) (P_45.symmetric h45)⟩

end DartLean

end
