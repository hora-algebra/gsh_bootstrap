module

public import GSH.Activity.Aperture

@[expose] public section

/-! Quantification over a declared origin with an unbounded
start displacement needs just one finite input residue. -/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))

def AtPort (L : Nat) (Q : Journal A M (Record D M V b Aux) d →
    PortRef A M V D b Aux d → Prop)
    (w : Journal A M (Record D M V b Aux) d) (i : Nat) :=
  ∃ a, a.Known L (Journal.erase w) ∧ a.output=i ∧ Q w a

variable {Q : Journal A M (Record D M V b Aux) g.d → PortRef A M V D b Aux g.d → Prop}

theorem at_known (k : a.Known L (Journal.erase w)) (pos : 0<L) :
    AtPort L Q w a.output ↔ Q w a := by
  constructor
  · rintro ⟨m,f,u,e⟩
    rwa [f.same k pos u] at e
  exact fun y => ⟨_,k,rfl,y⟩

include F in
theorem outset : 0<L := by
  have := F.space.long
  have := F.space.facts
  omega

include F in
theorem at_marked {N : Int} (pos : 0<N)
    (test : PortData A M V D b Aux g.d → Int →
      Journal A M (Record D M V b Aux) g.d → Nat → Prop)
    (reg : ∀ f x, Marked (test f x))
    (eq : ∀ w a, Q w a ↔ test a.data ((a.input:Int)%N) w a.output) :
    Marked (AtPort L Q) := by
  let Vals := (Basis.listed g.d F.ha F.hm F.hd).prod (Listed.fin N.toNat)
  let key := fun (x : Fin N.toNat) => (x.val:Int)
  let cond := fun w i (x : PortData A M V D b Aux g.d × Fin N.toNat) =>
    (∃ r, r≤i ∧ Spot L (Journal.erase w) r i x.1 ∧ (r:Int)%N=key x.2) ∧
    test x.1 (key x.2) w i
  have reg' : Marked (fun w i => ∃ x, cond w i x) := by
    apply Marked.exists_of Vals
    intro x
    exact (((Spot.witness x.1 F.ha F.hm F.hd F.outset).erase.two
       (Marked.position pos).left (fun a b => a ∧ b=key x.2)).before).two (reg _ _) And
  apply reg'.iff
  intro w i _
  constructor
  · rintro ⟨⟨f,z⟩,⟨r,_,e,k⟩,y⟩
    exact ⟨⟨f,r,i⟩,e,rfl,(eq w _).mpr (by dsimp;rw [k];exact y)⟩
  rintro ⟨a,k,rfl,y⟩
  have h := Int.emod_nonneg (a.input:Int) (Int.ne_of_gt pos)
  have u := Int.emod_lt_of_pos (a.input:Int) pos
  let z : Fin N.toNat := ⟨((a.input:Int)%N).toNat,by omega⟩
  have l : key z=(a.input:Int)%N := Int.toNat_of_nonneg h
  exact ⟨(a.data,z),⟨_,Nat.le_of_add_right_le k.long.1,k,l.symm⟩,l.symm ▸ (eq w a).mp y⟩

end Almanac
end
end GSH.Mixed.Cold
