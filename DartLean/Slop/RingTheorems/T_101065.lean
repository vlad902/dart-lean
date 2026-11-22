module

public import DartLean.Slop.FPF.FPFQuotientDenoms
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101065` — von Neumann regular ∧ left FPF ⟹ strongly π-regular

**Source.**  S. Page, *Regular FPF rings*, Pacific J. Math. **79** (1978) 169–176: Theorem 9 (a
regular ring is left FPF iff it is left self-injective of bounded index) and Cor. 9.1 (such a ring
is Morita equivalent to a strongly regular ring).  Strong π-regularity is not stated there; it is
the standard consequence of bounded index.

**Proof formalized here** (it avoids Morita theory and Pierce stalks).
1. `R` regular and left FPF is left self-injective (Page; `FPFQuot.P_80_left_of_P_14_of_P_79_left'`),
   so `1 = g₁ + ⋯ + gₙ` with abelian idempotents `gᵢ` (Faith–Page 3.11G input,
   `FPFRegular.exists_orthogonal_abelian_sum`).
2. By Fisher–Snider (`FisherSnider.P_45_of_forall_isPrimeIdeal`) it suffices that every prime
   factor ring `Q = R ⧸ P` is strongly π-regular.
3. `Q` is prime and regular, `1 = ∑ ḡᵢ`, and each corner `ḡᵢQḡᵢ` has no nonzero square-zero
   element (in `R` the corner `gᵢRgᵢ` is strongly regular: `gsg = (gsg)²b`, and this identity
   passes to `Q`).  Hence every idempotent of the corner is central in it
   (`corner_idem_comm`), primeness makes the corner a division ring (`exists_mul_eq`), and
   `Qḡᵢ` is `0` or a simple left module (`isSimpleModule_span`).  So `Q = ∑ Qḡᵢ` is semisimple
   Artinian, hence strongly π-regular.
-/

namespace RegularFPFSPR

/-! ### The prime factor rings -/

section prime

variable {S : Type*} [Ring S]

/-- In a corner `gSg` with no nonzero square-zero element, idempotents of the corner commute with
every element of the corner. -/
theorem corner_idem_comm {g e c : S} (hg : g * g = g)
    (hnil : ∀ x : S, g * x = x → x * g = x → x * x = 0 → x = 0)
    (hge : g * e = e) (heg : e * g = e) (he : e * e = e) (hgc : g * c = c) (hcg : c * g = c) :
    e * c = c * e := by
  have h1 : e * c * (g - e) = 0 := by
    refine hnil _ ?_ ?_ ?_
    · rw [← mul_assoc, ← mul_assoc, hge]
    · rw [mul_assoc, sub_mul, hg, heg]
    · have : e * c * (g - e) * (e * c * (g - e)) = e * c * ((g - e) * e) * c * (g - e) := by
        noncomm_ring
      rw [this, sub_mul, hge, he, sub_self, mul_zero, zero_mul, zero_mul]
  have h2 : (g - e) * c * e = 0 := by
    refine hnil _ ?_ ?_ ?_
    · rw [← mul_assoc, ← mul_assoc, mul_sub, hg, hge]
    · rw [mul_assoc, heg]
    · have : (g - e) * c * e * ((g - e) * c * e) = (g - e) * c * (e * (g - e)) * c * e := by
        noncomm_ring
      rw [this, mul_sub, heg, he, sub_self, mul_zero, zero_mul, zero_mul]
  have h1' : e * c = e * c * e := by
    have : e * c * (g - e) = e * c - e * c * e := by rw [mul_sub, mul_assoc e c g, hcg]
    exact sub_eq_zero.mp (this ▸ h1)
  have h2' : c * e = e * c * e := by
    rw [sub_mul, sub_mul, hgc] at h2
    exact sub_eq_zero.mp h2
  rw [h1', h2']

/-- In a prime regular ring, a nonzero idempotent `g` whose corner has no nonzero square-zero
element has a division-ring corner; in particular every nonzero `y ∈ S g` generates `g` from the
left. -/
theorem exists_mul_eq (hprime : ∀ a b : S, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular S) {g : S} (hg : g * g = g) (hg0 : g ≠ 0)
    (hnil : ∀ x : S, g * x = x → x * g = x → x * x = 0 → x = 0) {y : S} (hy : y * g = y)
    (hy0 : y ≠ 0) : ∃ u, u * y = g := by
  obtain ⟨s, hs⟩ : ∃ s, g * s * y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime g y hcon with h | h
    · exact hg0 h
    · exact hy0 h
  obtain ⟨a, ha⟩ : ∃ a, a = g * s * y := ⟨_, rfl⟩
  rw [← ha] at hs
  have hga : g * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hg]
  have hag : a * g = a := by rw [ha, mul_assoc, hy]
  obtain ⟨w, hw⟩ := hreg a
  obtain ⟨e, he⟩ : ∃ e, e = g * w * a := ⟨_, rfl⟩
  have hge : g * e = e := by rw [he, ← mul_assoc, ← mul_assoc, hg]
  have heg : e * g = e := by rw [he, mul_assoc, hag]
  have hee : e * e = e := by
    calc e * e = g * w * (a * g * w * a) := by rw [he]; noncomm_ring
      _ = g * w * (a * w * a) := by rw [hag]
      _ = e := by rw [← hw, he]
  have hcentral : ∀ q : S, e * q * (g - e) = 0 := by
    intro q
    have hc := corner_idem_comm hg hnil hge heg hee (c := g * q * g)
      (by rw [← mul_assoc, ← mul_assoc, hg]) (by rw [mul_assoc, hg])
    have hgge : g * (g - e) = g - e := by rw [mul_sub, hg, hge]
    calc e * q * (g - e) = (e * g) * q * (g * (g - e)) := by rw [heg, hgge]
      _ = (e * (g * q * g)) * (g - e) := by noncomm_ring
      _ = (g * q * g) * (e * (g - e)) := by rw [hc]; noncomm_ring
      _ = 0 := by rw [mul_sub, heg, hee, sub_self, mul_zero]
  rcases hprime e (g - e) hcentral with h | h
  · exfalso
    apply hs
    calc a = a * w * a := hw
      _ = a * g * w * a := by rw [hag]
      _ = a * e := by rw [he]; noncomm_ring
      _ = 0 := by rw [h, mul_zero]
  · refine ⟨g * w * g * s, ?_⟩
    calc g * w * g * s * y = g * w * a := by rw [ha]; noncomm_ring
      _ = g := by rw [← he]; exact (sub_eq_zero.mp h).symm

/-- Such a nonzero idempotent generates a simple left ideal. -/
theorem isSimpleModule_span (hprime : ∀ a b : S, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular S) {g : S} (hg : g * g = g) (hg0 : g ≠ 0)
    (hnil : ∀ x : S, g * x = x → x * g = x → x * x = 0 → x = 0) :
    IsSimpleModule S (Submodule.span S {g}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨by simpa [Submodule.span_singleton_eq_bot] using hg0, fun N hN => ?_⟩
  by_contra hN0
  obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hN.le hyN)
  obtain ⟨u, hu⟩ := exists_mul_eq hprime hreg hg hg0 hnil
    (by rw [smul_eq_mul, mul_assoc, hg]) hy0
  have hgN : g ∈ N := by
    rw [← hu, ← smul_eq_mul]
    exact N.smul_mem u hyN
  exact hN.not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr hgN)

/-- A prime regular ring in which `1` is a finite sum of idempotents whose corners have no
nonzero square-zero element is semisimple. -/
theorem isSemisimpleRing (hprime : ∀ a b : S, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular S) {n : ℕ} (g : Fin n → S) (hg : ∀ i, g i * g i = g i)
    (hnil : ∀ i, ∀ x : S, g i * x = x → x * g i = x → x * x = 0 → x = 0)
    (hsum : ∑ i, g i = 1) : IsSemisimpleRing S := by
  have htop : ⨆ i ∈ {i | g i ≠ 0}, Submodule.span S {g i} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, x • g i := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum, hsum, mul_one]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : g i = 0
    · rw [h, smul_zero]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (show g i ≠ 0 from h)
        (Submodule.smul_mem _ x (Submodule.mem_span_singleton_self _)))
  refine isSemisimpleModule_of_isSemisimpleModule_submodule (fun i hi => ?_) htop
  have := isSimpleModule_span hprime hreg (hg i) hi (hnil i)
  infer_instance

end prime

/-! ### Back in `R` -/

variable {R : Type u} [Ring R]

/-- The corner of an abelian idempotent of a regular ring is strongly regular:
`gsg = (gsg)² b`. -/
theorem corner_eq_sq_mul (hreg : IsVonNeumannRegular R) {g : R} (hg : IsIdempotentElem g)
    (hab : IsAbelianIdem g) (s : R) :
    ∃ b, g * s * g = g * s * g * (g * s * g) * b := by
  obtain ⟨a, ha⟩ : ∃ a, a = g * s * g := ⟨_, rfl⟩
  rw [← ha]
  have hga : g * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hg.eq]
  have hag : a * g = a := by rw [ha, mul_assoc, hg.eq]
  obtain ⟨w, hw⟩ := hreg a
  have hw' : a = a * (g * w * g) * a := by
    calc a = a * w * a := hw
      _ = (a * g) * w * (g * a) := by rw [hag, hga]
      _ = a * (g * w * g) * a := by noncomm_ring
  obtain ⟨f, hf⟩ : ∃ f, f = a * (g * w * g) := ⟨_, rfl⟩
  have hgf : g * f = f := by rw [hf, ← mul_assoc, hga]
  have hfg : f * g = f := by rw [hf, mul_assoc, mul_assoc, hg.eq]
  have hff : IsIdempotentElem f := by
    change f * f = f
    calc f * f = (a * (g * w * g) * a) * (g * w * g) := by rw [hf]; noncomm_ring
      _ = f := by rw [← hw', hf]
  have hcomm := hab f hff hgf hfg s
  rw [← ha] at hcomm
  refine ⟨g * w * g, ?_⟩
  calc a = f * a := by rw [hf]; exact hw'
    _ = a * f := hcomm
    _ = a * a * (g * w * g) := by rw [hf, ← mul_assoc]

/-- **Core.**  A regular ring in which `1` is a finite sum of abelian idempotents is strongly
π-regular: every prime factor ring is semisimple (`isSemisimpleRing`), and Fisher–Snider. -/
theorem P_45_of_sum_abelianIdem (hreg : IsVonNeumannRegular R) {n : ℕ} (g : Fin n → R)
    (hg : ∀ i, IsIdempotentElem (g i)) (hab : ∀ i, IsAbelianIdem (g i)) (hsum : ∑ i, g i = 1) :
    P_45 R := by
  refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
  let π : R →+* P.ringCon.Quotient := P.ringCon.mk'
  have hπ : Function.Surjective π := P.ringCon.mk'_surjective
  have hz : ∀ a, π a = 0 ↔ a ∈ P := MarkovMaxPI.mk'_eq_zero_iff P
  have hprime : ∀ a b : P.ringCon.Quotient, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    rcases hP.2 a b fun r => (hz _).mp (by rw [map_mul, map_mul]; exact hab (π r)) with h | h
    · exact Or.inl ((hz a).mpr h)
    · exact Or.inr ((hz b).mpr h)
  have hregQ : IsVonNeumannRegular P.ringCon.Quotient := by
    intro x
    obtain ⟨x, rfl⟩ := hπ x
    obtain ⟨y, hy⟩ := hreg x
    exact ⟨π y, by rw [← map_mul, ← map_mul, ← hy]⟩
  have hnil : ∀ i, ∀ x : P.ringCon.Quotient, π (g i) * x = x → x * π (g i) = x → x * x = 0 →
      x = 0 := by
    intro i x h1 h2 h3
    obtain ⟨x, rfl⟩ := hπ x
    obtain ⟨b, hb⟩ := corner_eq_sq_mul hreg (hg i) (hab i) x
    have hx : π (g i * x * g i) = π x := by rw [map_mul, map_mul, h1, h2]
    rw [← hx, hb, map_mul, map_mul, hx, h3, zero_mul]
  have := isSemisimpleRing hprime hregQ (fun i => π (g i)) (fun i => by rw [← map_mul, (hg i).eq])
    hnil (by rw [← map_sum, hsum, map_one])
  exact (MarkovMaxPICore.P_148_left_and_P_45_of_isArtinianRing (A := P.ringCon.Quotient)).2

end RegularFPFSPR

variable {R : Type u} [Ring R]

/-- **T_101065** (matching `T_101065/LOG.yaml`, side codes `0:14 ∧ 2:79 ⟹ 0:45`):
*von Neumann regular ∧ left FPF ⟹ strongly π-regular.* -/
@[dart_ring_theorem]
theorem T_101065 : P_14 R ∧ P_79.left R → P_45 R := by
  rintro ⟨hreg, hfpf⟩
  have hinj : Module.Injective R R := FPFQuot.P_80_left_of_P_14_of_P_79_left' hreg hfpf
  obtain ⟨n, g, hg, hab, -, -, hsum⟩ :=
    FPFRegular.exists_orthogonal_abelian_sum hfpf hreg hinj IsIdempotentElem.one
  exact RegularFPFSPR.P_45_of_sum_abelianIdem hreg g hg hab hsum

/-- **T_101065, mirror** (`0:14 ∧ 3:79 ⟹ 0:45`): *von Neumann regular ∧ right FPF ⟹ strongly
π-regular.* -/
theorem T_101065_right : P_14 R ∧ P_79.right R → P_45 R := fun ⟨hreg, hfpf⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_45).mpr (T_101065 ⟨P_14.symmetric hreg, hfpf⟩)

end DartLean
