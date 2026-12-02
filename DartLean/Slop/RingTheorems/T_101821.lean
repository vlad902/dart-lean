module

public import DartLean.Slop.Divisibility.HereditaryACCPHelpers
public import DartLean.Slop.RingTheorems.T_117

@[expose] public section

/-! # Right ACCP implies left ACCP in a left hereditary ring

Among the images of finite stages of a split tower in the right regular module, take a maximal
principal ideal. Each finite complementary block beyond its stage then embeds split in that
stage. Iterating this argument produces an infinite orthogonal family if the tower has infinitely
many proper steps. The hereditary tower criterion then gives left ACCP.

No published source for this implication is known.
-/

namespace DartLean
namespace HereditaryACCP

variable {R : Type*} [Ring R]

/-- A split embedding from `eR` into `fR`, represented by left multiplication. -/
private structure Split (e f : R) where
  up : R
  down : R
  up_source : up * e = up
  target_up : f * up = up
  source_down : e * down = down
  down_target : down * f = down
  down_up : down * up = e

namespace Split

variable {e f g : R}

private def refl (he : IsIdempotentElem e) : Split e e :=
  ⟨e, e, he.eq, he.eq, he.eq, he.eq, he.eq⟩

private def trans (F : Split e f) (G : Split f g) : Split e g where
  up := G.up * F.up
  down := F.down * G.down
  up_source := by rw [mul_assoc, F.up_source]
  target_up := by rw [← mul_assoc, G.target_up]
  source_down := by rw [← mul_assoc, F.source_down]
  down_target := by rw [mul_assoc, G.down_target]
  down_up := by
    rw [mul_assoc, ← mul_assoc G.down, G.down_up, F.target_up, F.down_up]

private def image (F : Split e f) : R := F.up * F.down

private theorem image_idem (F : Split e f) : IsIdempotentElem F.image := by
  change F.up * F.down * (F.up * F.down) = F.up * F.down
  rw [← mul_assoc, mul_assoc F.up, F.down_up, F.up_source]

private theorem image_mul (F : Split e f) : F.image * f = F.image := by
  simp only [image, mul_assoc, F.down_target]

private theorem mul_image (F : Split e f) : f * F.image = F.image := by
  simp only [image, ← mul_assoc, F.target_up]

private def complement (F : Split e f) : R := f - F.image

private theorem complement_idem (F : Split e f) (hf : IsIdempotentElem f) :
    IsIdempotentElem F.complement := by
  rw [IsIdempotentElem, complement, mul_sub, sub_mul, sub_mul, hf.eq, F.image_mul,
    F.mul_image, F.image_idem.eq, sub_self, sub_zero]

private theorem complement_mul (F : Split e f) (hf : IsIdempotentElem f) :
    F.complement * f = F.complement := by
  rw [complement, sub_mul, hf.eq, F.image_mul]

private theorem mul_complement (F : Split e f) (hf : IsIdempotentElem f) :
    f * F.complement = F.complement := by
  rw [complement, mul_sub, hf.eq, F.mul_image]

private theorem down_complement (F : Split e f) : F.down * F.complement = 0 := by
  rw [complement, mul_sub, F.down_target, image, ← mul_assoc, F.down_up, F.source_down, sub_self]

private theorem complement_up (F : Split e f) : F.complement * F.up = 0 := by
  rw [complement, sub_mul, F.target_up, image, mul_assoc, F.down_up, F.up_source, sub_self]

private def intoComplement (F : Split e f) (hf : IsIdempotentElem f) :
    Split F.complement f :=
  ⟨F.complement, F.complement, (F.complement_idem hf).eq, F.mul_complement hf,
    (F.complement_idem hf).eq, F.complement_mul hf, (F.complement_idem hf).eq⟩

private def ontoImage (F : Split e f) : Split e F.image :=
  ⟨F.up, F.down, F.up_source, by rw [image, mul_assoc, F.down_up, F.up_source],
    F.source_down, by rw [image, ← mul_assoc, F.down_up, F.source_down], F.down_up⟩

private def nextComplement (F : Split e f) (G : Split f g) (hf : IsIdempotentElem f) :
    Split F.complement (F.trans G).complement where
  up := G.up * F.complement
  down := F.complement * G.down
  up_source := by rw [mul_assoc, (F.complement_idem hf).eq]
  target_up := by
    rw [complement, sub_mul, ← mul_assoc g, G.target_up, image, trans]
    change G.up * F.complement - (G.up * F.up * (F.down * G.down)) *
      (G.up * F.complement) = _
    rw [show (G.up * F.up * (F.down * G.down)) * (G.up * F.complement) =
        G.up * F.up * (F.down * (G.down * G.up) * F.complement) by noncomm_ring,
      G.down_up, F.down_target, F.down_complement, mul_zero, sub_zero]
  source_down := by rw [← mul_assoc, (F.complement_idem hf).eq]
  down_target := by
    change (F.complement * G.down) * (g - (F.trans G).image) = _
    rw [mul_sub, mul_assoc F.complement G.down g, G.down_target, image, trans]
    change F.complement * G.down - (F.complement * G.down) *
      (G.up * F.up * (F.down * G.down)) = _
    rw [show (F.complement * G.down) * (G.up * F.up * (F.down * G.down)) =
        (F.complement * (G.down * G.up) * F.up) * (F.down * G.down) by noncomm_ring,
      G.down_up, F.complement_mul hf, F.complement_up, zero_mul, sub_zero]
  down_up := by
    rw [mul_assoc, ← mul_assoc G.down, G.down_up, F.mul_complement hf,
      (F.complement_idem hf).eq]

private theorem nextComplement_proper (F : Split e f) (G : Split f g)
    (hf : IsIdempotentElem f) (hG : G.image ≠ g) :
    (F.nextComplement G hf).image ≠ (F.trans G).complement := by
  intro h
  apply hG
  change G.up * F.complement * (F.complement * G.down) =
    g - G.up * F.up * (F.down * G.down) at h
  rw [mul_assoc _ F.complement, ← mul_assoc F.complement, (F.complement_idem hf).eq] at h
  change G.up * ((f - F.up * F.down) * G.down) = _ at h
  rw [← mul_assoc, mul_sub, sub_mul, G.up_source, ← mul_assoc G.up F.up,
    mul_assoc (G.up * F.up) F.down] at h
  exact (sub_left_inj).mp h

end Split

private structure SplitChain (R : Type*) [Ring R] where
  e : ℕ → R
  idem : ∀ n, IsIdempotentElem (e n)
  step : ∀ n, Split (e n) (e (n + 1))
  proper : ∀ N, ∃ n, N ≤ n ∧ (step n).image ≠ e (n + 1)

namespace SplitChain

private def path (C : SplitChain R) (k : ℕ) : ∀ n : ℕ, Split (C.e k) (C.e (k + n))
  | 0 => Split.refl (C.idem k)
  | n + 1 => (C.path k n).trans (C.step (k + n))

/-- The complements of the image of the fixed stage form a split chain of their own. -/
private def tail (C : SplitChain R) (k : ℕ) : SplitChain R where
  e n := (C.path k n).complement
  idem n := (C.path k n).complement_idem (C.idem _)
  step n := (C.path k n).nextComplement (C.step (k + n)) (C.idem _)
  proper N := by
    obtain ⟨m, hm, hproper⟩ := C.proper (k + N)
    have hkm : k + (m - k) = m := by omega
    refine ⟨m - k, by omega, ?_⟩
    exact (C.path k (m - k)).nextComplement_proper _ _ (by rw [hkm]; exact hproper)

private theorem exists_ne_zero (C : SplitChain R) : ∃ n, C.e n ≠ 0 := by
  obtain ⟨n, -, hn⟩ := C.proper 0
  refine ⟨n + 1, fun h => ?_⟩
  apply hn
  have he := (C.step n).mul_image
  generalize (C.step n).image = d at *
  rw [h, zero_mul] at he
  exact he.symm.trans h.symm

/-- If principal right ideals satisfy ACC, a maximizing stage absorbs every later
complementary block. -/
private theorem exists_max_stage (C : SplitChain R) (hacc : P_88.right R) :
    ∃ k : ℕ, ∀ n, Nonempty (Split ((C.tail k).e n) (C.e k)) := by
  classical
  let A := {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}
  let span (a : R) : A := ⟨Ideal.span {MulOpposite.op a}, ⟨_, rfl⟩⟩
  let candidates : Set A := {I | ∃ k a, a * C.e k = a ∧ span a = I}
  have hwf : WellFounded (fun x y : A => y < x) := hacc
  obtain ⟨I, ⟨k, a, ha, rfl⟩, hmax⟩ :=
    hwf.has_min candidates ⟨span 0, 0, 0, zero_mul _, rfl⟩
  refine ⟨k, fun n => ?_⟩
  let F := C.path k n
  let c := F.complement
  let b := a * F.down + c
  have hb : b * C.e (k + n) = b := by
    change (a * F.down + F.complement) * C.e (k + n) = _
    rw [add_mul, mul_assoc, F.down_target, F.complement_mul (C.idem _)]
  have haup : b * F.up = a := by
    change (a * F.down + F.complement) * F.up = a
    rw [add_mul, mul_assoc, F.down_up, ha, F.complement_up, add_zero]
  have hbc : b * c = c := by
    change (a * F.down + F.complement) * F.complement = F.complement
    rw [add_mul, mul_assoc, F.down_complement, mul_zero,
      (F.complement_idem (C.idem _)).eq, zero_add]
  have hle : span a ≤ span b := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op F.up, congrArg MulOpposite.op haup⟩
  have hge : span b ≤ span a := by
    by_contra hn
    exact hmax (span b) ⟨k + n, b, hb, rfl⟩ (lt_of_le_not_ge hle hn)
  have hc : MulOpposite.op c ∈ (span a).val := hge (Ideal.mem_span_singleton'.mpr
    ⟨MulOpposite.op c, congrArg MulOpposite.op hbc⟩)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hc
  have har : a * r.unop = c := congrArg MulOpposite.unop hr
  have hi := F.complement_idem (C.idem (k + n))
  refine ⟨⟨C.e k * r.unop * c, c * a, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change (C.e k * r.unop * c) * c = _
    rw [mul_assoc, hi.eq]
  · rw [← mul_assoc, ← mul_assoc, (C.idem k).eq]
  · change c * (c * a) = _
    rw [← mul_assoc, hi.eq]
  · rw [mul_assoc, ha]
  · calc
      c * a * (C.e k * r.unop * c) = c * ((a * C.e k) * r.unop) * c := by noncomm_ring
      _ = c := by rw [ha, har, hi.eq, hi.eq]

end SplitChain

/-- A maximizing stage embedded in a residual idempotent. -/
private structure Residual (R : Type*) [Ring R] where
  p : R
  idem : IsIdempotentElem p
  chain : SplitChain R
  stage : ℕ
  absorb : ∀ n, Nonempty (Split ((chain.tail stage).e n) (chain.e stage))
  embed : Split (chain.e stage) p

/-- The next residual embeds inside the current one and leaves a nonzero summand behind. -/
private theorem Residual.refine (hacc : P_88.right R) (X : Residual R) :
    ∃ Y : Residual R, Y.p * X.p = Y.p ∧ X.p * Y.p = Y.p ∧ Y.p ≠ X.p := by
  classical
  let A := X.chain.tail X.stage
  obtain ⟨l, hl⟩ := A.exists_ne_zero
  let B := A.tail l
  obtain ⟨m, hm⟩ := B.exists_max_stage hacc
  let F := A.path l m
  let G := ((X.absorb (l + m)).some).trans X.embed
  let H := (F.intoComplement (A.idem _)).trans G
  let Y : Residual R := ⟨H.image, H.image_idem, B, m, hm, H.ontoImage⟩
  refine ⟨Y, H.image_mul, H.mul_image, ?_⟩
  intro heq
  have hkill : H.image * (G.up * F.up) = 0 := by
    change (G.up * F.complement * (F.complement * G.down)) * (G.up * F.up) = 0
    rw [show (G.up * F.complement * (F.complement * G.down)) * (G.up * F.up) =
      (G.up * F.complement * (F.complement * (G.down * G.up))) * F.up by noncomm_ring,
      G.down_up, F.complement_mul (A.idem _), mul_assoc, mul_assoc,
      F.complement_up, mul_zero, mul_zero]
  change H.image = X.p at heq
  rw [heq, ← mul_assoc, G.target_up] at hkill
  have h0 : F.up = 0 := by
    calc
      F.up = A.e (l + m) * F.up := F.target_up.symm
      _ = G.down * (G.up * F.up) := by rw [← mul_assoc, G.down_up]
      _ = 0 := by rw [hkill, mul_zero]
  apply hl
  have he := F.down_up
  rwa [h0, mul_zero, eq_comm] at he

private theorem SplitChain.false_of_acc (C : SplitChain R) (hacc : P_88.right R) : False := by
  classical
  obtain ⟨k, hk⟩ := C.exists_max_stage hacc
  let first : Residual R := ⟨1, one_mul 1, C, k, hk,
    ⟨C.e k, C.e k, (C.idem k).eq, one_mul _, (C.idem k).eq, mul_one _, (C.idem k).eq⟩⟩
  let seq : ℕ → Residual R := Nat.rec first fun _ X => (X.refine hacc).choose
  let p (n : ℕ) : R := (seq n).p
  have hstep (n : ℕ) : p (n + 1) * p n = p (n + 1) ∧
      p n * p (n + 1) = p (n + 1) ∧ p (n + 1) ≠ p n :=
    ((seq n).refine hacc).choose_spec
  let I (n : ℕ) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨Ideal.span {MulOpposite.op (1 - p n)}, ⟨_, rfl⟩⟩
  have hlt (n : ℕ) : I n < I (n + 1) := by
    obtain ⟨hmul, hmul', hne⟩ := hstep n
    apply lt_of_le_not_ge
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op (1 - p n), ?_⟩
      change MulOpposite.op ((1 - p (n + 1)) * (1 - p n)) = _
      simp only [mul_sub, sub_mul, one_mul, hmul, mul_one]
      congr 1
      abel
    · intro h
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
        (h (Ideal.mem_span_singleton_self (MulOpposite.op (1 - p (n + 1)))))
      have hEq : (1 - p n) * r.unop = 1 - p (n + 1) := congrArg MulOpposite.unop hr
      have hp : IsIdempotentElem (p n) := (seq n).idem
      have hzero : p n * (1 - p n) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
      have hcon := congrArg (p n * ·) hEq
      rw [← mul_assoc, hzero, zero_mul, mul_sub, mul_one, hmul'] at hcon
      exact hne (sub_eq_zero.mp hcon.symm).symm
  have hwf : WellFounded (fun x y : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} => y < x) := hacc
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range I) ⟨I 0, 0, rfl⟩
  exact hmin (I (n + 1)) ⟨n + 1, rfl⟩ (hlt n)

end HereditaryACCP

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101821 : P_88.right R ∧ P_70.left R → P_88.left R := by
  rintro ⟨hacc, hhered⟩
  apply HereditaryACCP.p88_left_of_tower hhered (T_117 (Or.inr hacc))
  intro v w z hT hp
  let C : HereditaryACCP.SplitChain R :=
    { e := v
      idem := fun n => (hT n).1
      step := fun n => by
        obtain ⟨-, hvw, hwv, hvz, hzv, hwz⟩ := hT n
        exact ⟨z n, w n, hzv, hvz, hvw, hwv, hwz⟩
      proper := fun N => by
        obtain ⟨n, hn, hproper⟩ := hp N
        exact ⟨n, hn, hproper⟩ }
  exact C.false_of_acc hacc

/-- The right hereditary form. -/
theorem T_101821_mirror : P_88.left R ∧ P_70.right R → P_88.right R :=
  fun ⟨hacc, hhered⟩ =>
    T_101821 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hacc, hhered⟩

end DartLean
