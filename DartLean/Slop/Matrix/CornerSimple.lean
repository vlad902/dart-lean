module

public import DartLean.Slop.Matrix.CornerMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # Simplicity passes to every nonzero corner

If `R` is a simple ring and `e ≠ 0` is an idempotent, then `eRe` is simple.  This is folklore (it
is the ring-theoretic content of "a simple ring is Morita-simple"), but the proof below needs no
Morita theory at all: it pulls a two-sided ideal `I` of `eRe` back to

```
J = {r : R | ∀ s t : R, e * (s * r * t) * e ∈ I}
```

which is manifestly a two-sided ideal of `R` (associativity absorbs the extra factors), contains
`a.1` for every `a ∈ I` (because `a.1` already absorbs `e` on both sides, so
`e * (s * a.1 * t) * e = (e s e) · a · (e t e) ∈ I`), and is therefore either `⊥` — forcing
`I = ⊥` — or `⊤`, in which case `s = t = 1` gives `e = (1 : eRe) ∈ I`, i.e. `I = ⊤`.

Note **no fullness is needed**, only `e ≠ 0`; and `e ≠ 0` is exactly what fullness buys over a bare
idempotent (`ne_zero_of_full`).  This is why `MP_8` holds and `MP_7` fails for the simplicity-based
properties `PROP_000004` (simple Artinian), `PROP_000029` (top simple) and `PROP_000030` (top
simple Artinian): at `e = 0` the corner is the zero ring, which is Artinian but never simple.
-/

namespace Corner

variable {R : Type u} [Ring R] {e : R}

/-- **A nonzero corner of a simple ring is simple.** -/
theorem isSimpleRing (he : IsIdempotentElem e) (he0 : e ≠ 0) [IsSimpleRing R] :
    IsSimpleRing he.Corner := by
  have hnt : Nontrivial he.Corner := ⟨⟨1, 0, fun hc ↦ he0 (congrArg Subtype.val hc)⟩⟩
  refine ⟨{ eq_bot_or_eq_top := fun I ↦ ?_ }⟩
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Or.inl rfl
  refine Or.inr ?_
  set J : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {r : R | ∀ s t : R, Corner.embed he (s * r * t) ∈ I}
    (by intro s t; simp)
    (fun {x y} hx hy ↦ by
      intro s t
      rw [show s * (x + y) * t = s * x * t + s * y * t by rw [mul_add, add_mul],
        Corner.embed_add]
      exact I.add_mem (hx s t) (hy s t))
    (fun {x} hx ↦ by
      intro s t
      rw [show s * (-x) * t = -(s * x * t) by rw [mul_neg, neg_mul], Corner.embed_neg]
      exact I.neg_mem (hx s t))
    (fun {x y} hy ↦ by
      intro s t
      rw [show s * (x * y) * t = (s * x) * y * t by simp [mul_assoc]]
      exact hy (s * x) t)
    (fun {x y} hx ↦ by
      intro s t
      rw [show s * (x * y) * t = s * x * (y * t) by simp [mul_assoc]]
      exact hx s (y * t)) with hJ
  have hmemJ : ∀ r : R, r ∈ J ↔ ∀ s t : R, Corner.embed he (s * r * t) ∈ I := by
    intro r; rw [hJ]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hsub : ∀ a : he.Corner, a ∈ I → a.val ∈ J := by
    intro a ha
    rw [hmemJ]
    intro s t
    have hval : Corner.embed he (s * a.val * t)
        = Corner.embed he s * a * Corner.embed he t := by
      refine Corner.val_inj he ?_
      simp only [Corner.coe_embed, Corner.coe_mul]
      have h1 : e * a.val = a.val := Corner.e_mul_coe he a
      have h2 : a.val * e = a.val := Corner.coe_mul_e he a
      have s3 : e * s * a.val * e = e * s * a.val := by
        rw [mul_assoc (e * s) a.val e, h2]
      have s2 : e * s * a.val * (e * t * e) = e * s * a.val * t * e := by
        rw [← mul_assoc (e * s * a.val) (e * t) e, ← mul_assoc (e * s * a.val) e t, s3]
      have s1 : e * s * e * a.val = e * s * a.val := by
        rw [mul_assoc (e * s) e a.val, h1]
      rw [s1, s2]
      simp [mul_assoc]
    rw [hval]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ ha)
  obtain ⟨a, ha, hane⟩ : ∃ a : he.Corner, a ∈ I ∧ a ≠ 0 := by
    by_contra hcon
    refine hI (TwoSidedIdeal.ext fun q ↦ ?_)
    simp only [TwoSidedIdeal.mem_bot]
    refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ I.zero_mem⟩
    by_contra hq0
    exact hcon ⟨q, hq, hq0⟩
  have hJne : J ≠ ⊥ := by
    intro hbot
    exact hane (Corner.val_inj he ((TwoSidedIdeal.mem_bot R).1 (hbot ▸ hsub a ha)))
  have hJtop : J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJne
  have h1 : (1 : R) ∈ J := by rw [hJtop]; trivial
  have hone := (hmemJ 1).1 h1 1 1
  simp only [mul_one, Corner.embed_one] at hone
  exact I.eq_top hone

end Corner

end DartLean
