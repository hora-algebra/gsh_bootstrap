module

public import GSH.Service.Outer

@[expose] public section

/-!
The earlier visit of a short single V is recovered through
the actual site list and the arithmetic period of the lift.
There is no quantification over possible past visit lists.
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
variable {I : Type} {num : Int}
    (reg : Pilot.Registry I num S.F.N) (step : Int)
    {d : Nat} {c j' : Nat} {l : S.tag} {o : V}

theorem drive (ready : West.Ready S s step) (l : S.tag) :
    Arc (fun (_ : Incidence.Program A M V D b Aux g.d) i j =>
      West.Drive S reg step (j-i) l) := by
  have obs : Arc (fun (_ : Incidence.Program A M V D b Aux g.d) i j =>
      (↑(j-i:Nat):Int)%(step*reg.width)) := by
    apply (Tri.central (Observable.position (Int.mul_pos ready.pos reg.positive))).congr
    intro x y z
    dsimp only
    rw [head_advance,Nat.add_sub_cancel_left]
  apply ((Arc.cap step.toNat).two obs Prod.mk).marks.by_equal
  intro x y z x' y' z' eq
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  apply propext
  exact West.drive_congr ready (by rw [Nat.min_comm,Nat.min_comm _ step.toNat];exact u) v

def westAt (t : Incidence.Program A M V D b Aux g.d) (i j : Nat) (l : S.tag) :=
  Tape.WellFormed L t ∧ West.Names S reg step s (F.line t) j i l

theorem west_arc (ready : West.Ready S s step) (l : S.tag) :
    Arc (fun t i j => F.westAt S reg step t i j l) := by
  have alive := F.cold.live.current
  have late := ((Arc.limit (2*s.δ)).two alive.right And).between (Arc.limit 0)
  apply ((alive.left.two (drive (A:=A) (g:=g) (D:=D) (b:=b) (Aux:=Aux) S reg step ready l)
    And).two late (fun a b => a ∧ ¬b)).iff
  intro t i j ij _
  constructor
  · rintro ⟨⟨⟨wf,lo,site⟩,a⟩,none⟩
    exact ⟨wf,site,lo,ij,a,fun x l u z y =>
      none ⟨x,by omega,u,⟨l,wf,z,y⟩,by omega⟩⟩
  · rintro ⟨wf,site,lo,_,a,h⟩
    refine ⟨⟨⟨wf,lo,site⟩,a⟩,?_⟩
    rintro ⟨x,_,u,⟨l,_,z,y⟩,_⟩
    exact h x l u z y

end Almanac
end
end GSH.Mixed.Cold
