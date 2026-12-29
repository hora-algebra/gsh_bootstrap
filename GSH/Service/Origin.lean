module

public import GSH.Service.Halt

@[expose] public section

/-!
Two ways of reading a right-only numerical claim, both
transporting the same kind of quantity to the halt.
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

def transfer (z : Int) (x : V) :=
  Earlier.value (fun (_ : Incidence.Program A M V D b Aux g.d) i j (_ : Unit) =>
    (i:Int)=j+z) (fun t i j _ => T.act x (prod T (between t i j)))

include F in
theorem transfer_marked (z : Int) (x : V) :
    Marked (transfer (T:=T) (D:=D) (b:=b) (Aux:=Aux) (g:=g) z x) :=
  Earlier.marked ((Arc.signed z).map (fun q (_ : Unit) => q))
    ((Arc.product T F.hm).map (fun m _ => T.act x m)) (fun {_ _ _ _ _ _} _ _ h k => ⟨by omega,rfl⟩)

theorem transfer_true {z : Int} (x : V) (le : i≤j) (w : (i:Int)=j+z) :
    transfer (T:=T) z x t j=some (T.act x (prod T (between t i j))) := by
  unfold transfer
  apply Earlier.known (a:=()) (t:=t) (p:=fun _ i j _ => (i:Int)=j+z) (fun {_ _ _ _ _ _} _ _ h k => ⟨by omega,rfl⟩) _ le
  exact w

def vAt (x : Record D M V b Aux) (t : Incidence.Program A M V D b Aux g.d) (j : Nat) :=
  match x.x with
  | none => none
  | some u =>
    if u.exact ∧ u.span.val≤L then F.shortAt S reg step (u.span.val-100*(s.δ:Int)) t j
    else x.source.bind (fun y =>
      -- A true long origin is at most 100 R+d before the aligned entrance.
      -- Reject an arbitrary earlier signed offset to keep this reading local.
      if -(s.δ:Int)≤y.offset then transfer (T:=T) (y.offset-100*s.δ) y.claim t j else none)

theorem vAt_marked (ready : West.Ready S s step) (x : Record D M V b Aux) :
    Marked (F.vAt S reg step x) := by
  have blank : Marked (fun (_ : Incidence.Program A M V D b Aux g.d) _ => (none : Option V)) :=
    F.scalar.map (fun _ => none)
  unfold vAt
  cases x.x with
  | none => exact blank
  | some a =>
    simp only
    by_cases ok : a.exact ∧ a.span.val≤L
    · simp only [ite_eq_left ok]; exact F.short_marked S reg step ready _
    simp only [ite_eq_right ok]
    cases x.source
    · exact blank
    next y =>
      by_cases near : -(s.δ:Int)≤y.offset
      · simp only [Option.bind_some,ite_eq_left near]
        exact F.transfer_marked _ _
      simp only [Option.bind_some,ite_eq_right near]
      exact blank

end Almanac
end
end GSH.Mixed.Cold
