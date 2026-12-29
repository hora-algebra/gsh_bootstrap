module

public import GSH.Mixed.Geom.CostPower

@[expose] public section

/-! Cost bounds on any unshortened guarded strip. They apply
also on subintervals specified by projected letter positions. -/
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

variable {beginAt origin target width pitch len : Nat} {f : Line α}

open GSH.Mix.Runs
open GSH.Recall
variable {cost : Nat}


def stripWidth (s : GSH.Sites.Scale) (g : RawScale) (C : Code α M) (k : Nat) :=
  2*GSH.Sites.Minima.span s C + reserve g k*(s.g-1) + 1000*s.δ

def stripLength (s : GSH.Sites.Scale) (g : RawScale) (C : Code α M) (k cost : Nat) :=
  (cost*s.δ/s.g+2)*stripWidth s g C k

theorem Straight.paid (fixed : Straight K w a b) (text : A.text=K.project w T y)
    (bare : Bare R w a b k) (left : K.coord w a≤i) (right : j≤K.coord w b)
    (through : j≤A.stop) (length : i+stripLength s g C k cost≤j) :
    A.cost i+cost*s.δ < A.cost j := by
  have clear := (fixed.noPower text bare A.space.align).sub left right
  apply GSH.Sites.Minima.strip C (canonical _ _) (L:=stripWidth s g C k)
    ⟨Nat.le_refl _⟩ clear (R:=A.chart) through A.within (fun _ => Iff.rfl) A.ends
  exact length

theorem InLane.from_band (view : (R.layout w).Offers (.high beginAt))
    (text : A.text=K.project w T y)
    (size : L≤80*g.base) (small : seamMargin K≤s.R) (width : s.δ≤K.pre)
    (site : A.line.site i) (live : i<A.stop)
    (lo : K.coord w beginAt+9*g.G≤i) (hi : i≤K.coord w beginAt+11*g.G) :
    ∃ origin, InLane A K w y beginAt origin i := by
  let u := beginAt+(i-K.coord w beginAt)
  have := ((high_corridor view).straight text).fix u (Nat.le_add_right ..)
    (by unfold u;omega)
  exact ⟨u,view,text,⟨by unfold u;omega,by unfold u;omega⟩,by unfold u at *;omega,
    site,live,size,small,width⟩

theorem guard_cost (view : (R.layout w).Offers (.high beginAt))
    (text : A.text=K.project w T y)
    (h : stripLength s g C (4000*g.base) cost≤g.G)
    (start : K.coord w beginAt≤i)
    (last : i+g.G≤K.coord w beginAt+20*g.G)
    (through : i+g.G≤A.stop) :
    A.cost i+cost*s.δ < A.cost (i+g.G) := by
  have straight := (high_corridor view).straight text
  have := straight.fix (beginAt+20*g.G) (Nat.le_add_right ..) (Nat.le_refl _)
  exact straight.paid text (Trial.high_bare view) start (by omega) through (by omega)

end
end GSH.Mixed.Geom
