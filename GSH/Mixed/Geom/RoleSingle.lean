module

public import GSH.Mixed.Geom.RoleSigns
public import GSH.Mixed.Geom.PanelU

@[expose] public section

/-! On a physical single U receipt, every nonempty declaration
after the chosen output is strictly exposed on the high side.
The negative possible age at an unaligned seam is essential. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


theorem Panel.Actual.raw_later
    (z : Z.Actual y) (active : Z.frame.kind≠.passive)
    (start : (K.coord w b:Int)<Z.nominalStart) (safe : SignedRight K w b) :
    b<Z.run.lo := by
  have step : b<Z.first := by
    apply Nat.lt_of_not_ge
    intro bad
    have le := (K.coord_mono w bad).1
    rw [z.coords.1] at le
    have := Z.geometry
    omega
  have := Z.enter
  have := Z.frame.startTrim.isLt
  have := K.wide
  have := g.positive
  apply Nat.lt_of_not_ge
  intro early
  have hi : b≤Z.run.hi := by
    have := Z.ok.inner
    have := Z.ok.early
    unfold Panel.first at step
    omega
  have armed := (Z.ok.run.exposed early hi).armed active safe
  have := Z.ok.run.west_short (a:=b) (x:=2*K.pre) (by omega)
  omega

theorem Group.Sender.strict_later (send : Group.Sender K w B)
    (link : Group.ToHigh K w B b) (east : Trial.EastBand P w b)
    (left : U.Actual y) (entry : U.run=B.run)
    (right : Z.Actual y) (active : Z.frame.kind≠.passive) (after : U.stop≤Z.start) :
    b<Z.run.lo := by
  obtain ⟨l,r,m,route⟩ := send.route east.right link
  have cover := east.bank.cover.guard
  have room : b+3*g.d<b+shelter g := by have := allowances g;have := g.positive;omega
  have late := send.impossible east.right link cover room east.quiet.quiet
    left entry right active after
  rw [send.placed route cover left entry] at late
  exact right.raw_later active late east.quiet

end
end GSH.Mixed.Geom

