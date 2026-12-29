module

public import GSH.Activity.Aperture
public import GSH.Incidence.Window

@[expose] public section

/-! Reading the first microscopic future marker at or after
an arbitrary gap. The window must be present on the tape in
every actual use of the result. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
open High Mix.Microscopic
namespace Compass
variable (B : GSH.Orbit.Lamp A) (e : A) {t u : Tape A M Y d}

def ray (t : Tape A M Y d) := B.right (High.line e (letters t))

theorem read_ray (ha : Listed A) :
    Marked (fun (t : Tape A M Y d) i => ray B e t i) := by
  apply (Bilateral.right ((Observable.initial ha B.k.toNat).via
    (Passes.letters (M:=M) (D:=Y) (d:=d)))).map
    (fun w => B.right (High.line e w) 0) |>.iff
  intro x y
  dsimp only
  rw [ray,letters_append,←Int.add_zero (headAt x:Int),←B.east]
  have a := High.window (a:=e) (letters x++letters y) (headAt x) B.k.toNat
  rw [show headAt x=(letters x).length from rfl,List.drop_left] at a
  have m := B.kp
  rw [show (B.k.toNat:Int)=0+B.k by omega] at a
  exact ⟨B.future _ _ _ (fun i l h => (a i l h).symm),B.future _ _ _ a⟩

theorem next_ray (ha : Listed A) :
    Arc (fun (t : Tape A M Y d) i j => Next (ray B e t) i j) := by
  apply (read_ray (Y:=Y) (d:=d) (M:=M) B e ha).right.first.iff
  intro t i j lo _
  constructor
  · rintro ⟨m,k⟩
    refine ⟨m,by omega,fun a h g => Int.le_of_not_gt (fun l => ?_)⟩
    exact k ⟨a.toNat,by omega,by omega,by dsimp only; rwa [Int.toNat_of_nonneg (by omega : 0≤a)]⟩
  rintro ⟨m,_,k⟩
  refine ⟨m,?_⟩
  rintro ⟨j',h,lt,r⟩
  have := k _ r (by omega)
  omega

theorem agrees (past : SamePast t u q) :
    Mix.Period.Same 0 q (High.line e (letters t)) (High.line e (letters u)) := by
  obtain ⟨x,y,z,rfl,rfl,p⟩ := past
  intro i lo hi
  rw [letters_append,letters_append]
  simp only [High.line,List.getElem?_append_left (show i.toNat<(letters x).length by omega)]

theorem send {x y : Int} (past : SamePast t u q) (r : Next (ray B e t) x y)
    (pos : 0≤x) (hi : y+B.k≤q) : Next (ray B e u) x y :=
  Mix.Terminal.actual_next B.future r (r:=q)
    (fun i g h => (agrees (t:=t) (u:=u) (q:=q) e past i (by omega) h).symm) hi

end Compass
end
end GSH.Mixed.Cold
