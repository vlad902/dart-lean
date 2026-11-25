module

public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.FPF.FPFSimpleTop

/-! # `T_101336` — semiregular ∧ right FPF ∧ left coherent ∧ top simple ⟹ top simple Artinian

Let `R` be semiregular (`P_50`), right FPF (`P_79.right`), left coherent (`P_87.left`) with
`B = R ⧸ J(R)` simple (`P_29`). Suppose `B` is not Artinian.

1. In the simple, regular, non-Artinian ring `B` every nonzero idempotent splits into two
   orthogonal nonzero idempotents (an unsplittable one would generate a minimal left ideal, and a
   simple ring with a minimal left ideal is Artinian).
2. By Zorn, take a right ideal `S` of `R` maximal among those in which every element is fixed from
   the left by an idempotent of `S` and with `S + J(R) ≠ R`. If `a S = 0` with `a ∉ J(R)`, a
   nonzero idempotent `h ∈ B` with `h S̄ = 0` splits as `h = q + q'`; lifting `q` to an idempotent
   `Q` and enlarging the fixers (`F ↦ F + (1 - F) Q σ`, possible because `f B ∩ q B = 0`) shows
   that `S + Q R` is a larger such right ideal. So the left annihilator of `S` lies in `J(R)`.
3. Hence every functional on the cyclic right module `R ⧸ S` takes values in `J(R)`, so it is not
   a generator; by right FPF it is not faithful, giving `x ≠ 0` with `R x ⊆ S`.
4. For every nonzero `v ∈ B`, simplicity gives `b` with `b v ∉ S̄`; lift `b v` to `a`, fix `a x ∈ S`
   by an idempotent `F ∈ S`; then `(1 - F) a ∈ l(x)` has image `(1 - F̄) b v ≠ 0` in `B v`. So the
   image of `l(x)` in `B` is a proper (Nakayama) and essential left ideal.
5. Left coherence makes `l(x)`, the kernel of `R → R x`, finitely generated, so its image in the
   regular ring `B` is `B e` for an idempotent `e`, which is essential only if `e = 1`:
   a contradiction.

The argument avoids the injective hull of `B`. Coherence is used only through
"every left annihilator `l(x)` is finitely generated" (left P-coherence, not a DaRT property);
the core statement `FPFSimpleTop.isArtinianRing_of_fg_ker_mulRight` takes exactly that. Nilness of
`J(R)` and splitting of `R → B` are not used.

Citation: none. No published source is known for this statement.
-/

@[expose] public section

namespace DartLean

universe u

/-- **T_101336.** A semiregular, right FPF, left coherent ring whose quotient by the Jacobson
radical is simple has simple Artinian top. -/
@[dart_ring_theorem]
theorem T_101336 {R : Type u} [Ring R] :
    P_50 R ∧ P_79.right R ∧ P_87.left R ∧ P_29 R → P_30 R := by
  rintro ⟨h50, h79, h87, h29⟩
  exact ⟨h29, FPFSimpleTop.isArtinianRing_of_fg_ker_mulRight h50 h79 h29
    (FPFSimpleTop.fg_ker_mulRight_of_P_87 h87)⟩

end DartLean
