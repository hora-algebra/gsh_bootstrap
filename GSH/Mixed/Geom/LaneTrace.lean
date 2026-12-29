module

public import GSH.Mixed.Geom.LaneBound

@[expose] public section

/-! The first mismatch detected on the visible tape is the
natural right endpoint in the original word. -/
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


structure LaneTrace (R : Raw α g) (w : Word α) (origin i width target pitch : Nat)
    (f : Line α) (F : Run α) : Prop where
  run : F.Yes R w 0
  near : F.lo≤origin+width
  last : F.hi+i=origin+target
  period : F.q=pitch
  phase : F.f=shift f ((i:Int)-origin)

namespace InLane
variable (lane : InLane A K w y beginAt origin i)
include lane

theorem trace (run : Periods.Broken T R A.text (i+width) target pitch f)
    (near : width≤100*s.R) :
    ∃ F, LaneTrace R w origin i width target pitch f F := by
  have := run.positive
  have := run.long
  have := lane.size_bound
  have := g.thick
  obtain ⟨F,yes,lo,hi,per,phase⟩ := lane.trace_clip run.run (by omega) near
  have := (lane.inside yes (by omega) (by omega)).2
  refine ⟨F,yes,lo,?_,per,phase⟩
  apply Nat.le_antisymm _ (by omega)
  apply Nat.le_of_not_gt
  intro late
  let c := origin+(target-i)
  have offset : c+i=origin+target := by unfold c;omega
  have raw := yes.support.letters c (by omega) (by omega)
  obtain ⟨eq,obs⟩ := lane.raw_at (x:=c) (by omega) (by omega)
  rw [show K.coord w c=target by omega,raw,phase,shift,
    show (i:Int)-origin+c=target by omega] at obs
  exact run.broken obs

theorem trace_onset (run : Periods.Match T R A.text i width len pitch target f)
    (early : CleanRun T R A.text (i+a) target pitch f)
    (long : 2*g.d≤len) (before : a≤width) (near : width≤100*s.R)
    (h : LaneTrace R w origin i width target pitch f F) :
    F.lo≤origin+a := by
  have := run.long
  have := lane.size_bound
  obtain ⟨G,new,lo,hi,_,_⟩ := lane.trace_clip early (by omega) (by omega)
  have := (lane.inside new (by omega) (by have := g.positive;omega)).2
  have := h.near
  have := h.last
  have same := h.run.unique new (by omega)
  subst G
  exact lo

end InLane
namespace LaneTrace
variable (h : LaneTrace R w origin i width target pitch f F)
include h

theorem position : shift F.f F.hi=shift f target := by
  have := h.last
  funext x
  rw [h.phase,shift,shift,shift]
  congr 1
  omega

theorem local_eq {u : Int} (pos : u+origin=i+(c:Int)) :
    shift F.f c=shift f u := by
  funext x
  rw [h.phase,shift,shift,shift]
  congr 1
  omega

theorem front {u : Int} (pos : u+origin=i+(c:Int)) (late : u+2*g.d≤target) :
    c+2*g.d≤F.hi := by have := h.last;omega

theorem far {u : Int} (pos : u+origin=i+(c:Int))
    (past : i+width+2*K.pre+2*g.d≤u) :
    F.lo+2*K.pre+2*g.d≤c := by have := h.near;omega

end LaneTrace
end
end GSH.Mixed.Geom
