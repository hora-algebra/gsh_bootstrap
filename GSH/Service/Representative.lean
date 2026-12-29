module

public import GSH.Service.Announced
public import GSH.Dispatch.Clearance

@[expose] public section

/-!
For an exposed left, moving the reference by any nonnegative
number of periods of the grid leaves both its projected arithmetic
instruction and the actual first site unchanged in a deep strip.
-/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}
open Mix.Tiles
variable {c h : Nat} {θ : Bool}

def aim (t : Incidence.Program A M V D b Aux g.d) (x : Nat) (θ : Bool) :=
  (F.line t).pick (GSH.Sites.front s x (Dispatch.bit s θ))

def Represents (m : PortRef A M V D b Aux g.d) (c h : Nat) :=
  m.saved.atU m.right=(h:Int) ∧ m.input+1≤c ∧
    (c=h ∨ (c≤h ∧ F.P.program.S∣(h:Int)-c ∧ h+500*s.R≤m.output))

variable {F S}

theorem Represents.stable (r : F.Represents m c h)
    (wf : Tape.WellFormed L t) (yes : m.Known L t) (θ : Bool) :
    F.seam t c=F.seam t h ∧ F.aim t c θ=F.aim t h θ := by
  rcases r with ⟨_,_,rfl|⟨early,period,late⟩⟩
  · exact ⟨rfl,rfl⟩
  rename_i l
  let W := F.actual t wf
  obtain ⟨u,f,v,ok,start,stop,_⟩ := Spot.installed (A:=W) yes
  have wide := ok.full.1
  have room := F.space.room
  have left : W.Tiled F.P (F.o t) := rfl
  obtain ⟨k,e⟩ := period
  have sample := left.window (p:=c) (J:=h-c) (H:=0) (K:=0) (j:=k) ok.low
    (by rw [Int.mul_comm k];omega) (by omega)
    (by have := F.P.nonnegative; omega) (by omega) c (by omega) (by omega)
  have tile : F.grid t h=(F.grid t c).move (h-c:Int) := by
    rw [show ((h-c:Nat):Int)=(h-c:Int) by omega,
      show (c:Int)+(h-c)=h by omega] at sample
    exact sample
  constructor
  · simp only [seam,top,tile,Tile.move]
    omega
  · exact W.pure_offer ok.low (Dispatch.allowed θ s) (Dispatch.allowed θ s)
      (by omega) (by omega) (by omega) (by omega)

theorem Represents.later (r : F.Represents m c h)
    (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (live : F.aim t c θ<(F.line t).bound) : m.output<F.aim t c θ := by
  let W := F.actual t wf
  obtain ⟨u,f,v,ok,start,stop,_⟩ := Spot.installed (A:=W) yes
  have l : min (GSH.Sites.front s c (Dispatch.bit s θ)) (F.line t).bound≤F.aim t c θ :=
    (GSH.Recall.search _ _ _).lower
  have valid : W.line.site (F.aim t c θ) := (GSH.Recall.search _ _ _).yes live
  have := r.2.1
  have := ok.slot_before
  unfold GSH.Sites.front at l
  apply Nat.lt_of_not_ge
  intro bad
  exact W.ends.before W.signals ok.center ok.low (x:=F.aim t c θ) (by omega)
    (show F.aim t c θ<post s u f v by omega) ((W.site _).mp valid)

end Almanac
end
end GSH.Mixed.Cold
