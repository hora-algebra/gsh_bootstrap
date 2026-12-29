module

public import GSH.Mixed.Geom.Shapes

@[expose] public section

/-! The longer preview supplies at least 40C full copies, as
well as the five-d margin needed for the virtual-past test. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b n : Nat} {G : Run α} {B : Group α} {P : Pins K}

theorem Run.Sees.far (seen : F.Sees R w G) (long : 45*K.C≤G.count R) :
    F.stop R+40*K.C*G.q≤G.hi ∧ F.stop R+5*g.d≤G.hi := by
  have := g.positive
  have := K.wide
  have := K.setup
  have := seen.2.1.inner (by omega)
  have := seen.2.2
  have grow := Nat.mul_le_mul_right G.q long
  rw [show 45*K.C=40*K.C+5*K.C by omega,Nat.add_mul] at grow
  have := Nat.le_mul_of_pos_right (5*K.C) seen.2.1.positive
  unfold Run.stop Run.pos at *
  omega

theorem Run.Long.past (_h : F.Long w K i) (_yes : F.Yes R w L)
    (late : F.pos R i < F.pos R j) :
    F.pos R i+F.q≤F.pos R j := by
  have ij : i+1≤j := Nat.lt_of_not_ge (fun t => Nat.not_le_of_gt late (pos_mono t))
  have := Run.pos_mono (A:=F) (R:=R) ij
  rw [F.pos_add,Nat.one_mul] at this
  exact this

namespace RightTest
variable (h : RightTest P w b) (ok : B.Good K w) (cut : B.last R=b)
include h ok cut

theorem small_preview (small : B.run.q≤K.Q₀) (k : B.run.Long w K i) :
    b≤B.run.pos R i+400*K.Q₀ := by
  obtain ⟨F,seen,long,hi,spot⟩ := k
  have := ok.bounds
  have := ok.last_aligned.bounds
  have far := seen.far long
  have := seen.2.1.offset
  have := spot.bounds
  have := B.run.pos_start R i
  have := ok.1.offset
  by_cases early : b≤B.run.pos R i
  · omega
  have strong := h.permitted seen.2.1 (by omega) (by omega)
  have s := Pins.separate (b:=B.run.pos R i) seen.2.1 ok.1 (Ne.symm seen.1) strong small
    (by omega) (by omega) (by omega) (by omega)
  omega

theorem large_preview (large : K.Q₀<B.run.q) (k : B.run.Long w K i) :
    B.run.pos R i=b := by
  have y := P.no_right ok cut large h.reject
  have eq := ok.right_length
  rw [y,Nat.zero_mul,Nat.add_zero,cut] at eq
  have live : B.run.pos R i≤b := by
    obtain ⟨_,_,_,hi,_⟩ := k
    rw [←eq]
    exact Run.pos_mono hi
  by_cases short : B.run.pos R i=b
  · exact short
  have past := k.past ok.1 (j:=B.run.count R) (show B.run.pos R i < B.run.stop R by omega)
  change B.run.pos R i+B.run.q≤B.run.stop R at past
  obtain ⟨F,seen,long,_,spot⟩ := k
  have far := seen.far long
  have := seen.2.1.offset
  have := spot.bounds
  have := ok.bounds
  have := B.run.pos_start R i
  have := ok.1.offset
  exact (Pins.no_parallel ok.1 seen.2.1 large (cut ▸ ok.last_aligned)
    (by omega) (by omega) (by omega) h.virtual (by omega)).elim

end RightTest
end
end GSH.Mixed.Geom
