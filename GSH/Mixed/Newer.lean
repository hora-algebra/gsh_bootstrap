module

public import GSH.Mixed.AtAge

@[expose] public section

/-!
Fresh cache history at a payment before the possible deletion.
The list supplied to the installation mechanism is first cut
by the actual span of this episode. Older surviving entries
must be inherited and cannot be reconstructed from raw posts.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

namespace Almanac
variable (F)

def seenAt (w : Journal α M (Record D₀ M V b Aux) g.d) (q m : Nat) :=
  Earlier.value (fun w i j (_ : Unit) =>
    permitted L w ∧ AtAge (F.changed w) i j m)
    (fun w i _ _ => F.readPost (erase w) i) w q

theorem only_visit (m : Nat) : Earlier.Unique
    (fun w i j (_ : Unit) => permitted L w ∧ AtAge (F.changed w) i j m) :=
  fun _ _ a b => ⟨a.2.unique b.2,rfl⟩

theorem seen_marked (m : Nat) : Marked (fun w q => F.seenAt w q m) :=
  Earlier.marked ((F.recorded.at_age m).map (fun y (_ : Unit) => y))
    (F.post_marked.erase.left.map (fun p _ => p)) (F.only_visit m)

def newAt (w : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) :
    Register p.L (Content p M V) :=
  fun x => (F.seenAt w q x.val).join.map Sum.inl

theorem new_at_marked : Marked F.newAt :=
  Marked.families (Listed.fin _) (fun i => (F.seen_marked i.val).map (fun k => k.join.map Sum.inl))

def newer (w : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) :=
  Register.reveal Content.target (F.newAt w q)

theorem newer_marked : Marked F.newer :=
  F.new_at_marked.map (Register.reveal Content.target)

variable {F}

theorem seen_visit (ok : permitted L w) (le : i≤q) (e : AtAge (F.changed w) i q m) :
    F.seenAt w q m=some (F.readPost (erase w) i) :=
  Earlier.known (t:=w)
    (p:=fun w i j (_ : Unit) => permitted L w ∧ AtAge (F.changed w) i j m)
    (F.only_visit m) (fun w i _ _ => F.readPost (erase w) i)
    (a:=()) le ⟨ok,e⟩

theorem newer_visit (ok : permitted L w) (le : i≤q) (e : AtAge (F.changed w) i q m)
    (inside : m<p.L.d) :
    F.newer w q m=(F.readPost (erase w) i).map
      (fun z => Register.emit Content.target (.inl z)) := by
  simp only [newer,Register.reveal,dite_eq_left inside,newAt,seen_visit ok le e]
  cases F.readPost (erase w) i <;> rfl

theorem witnessed {x : Pay.Packet (Content p M V)}
    (h : F.newer w q m=some x) :
    ∃ i c, permitted L w ∧ m<p.L.d ∧ i≤q ∧ AtAge (F.changed w) i q m ∧
      F.readPost (erase w) i=some c ∧ x=Register.emit Content.target (.inl c) := by
  rw [newer,Register.reveal] at h
  split at h
  · next inRange =>
    obtain ⟨y,u,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z,v,rfl⟩ := Option.map_eq_some_iff.mp u
    change (F.seenAt w q m).join=some z at v
    have l : F.seenAt w q m=some (some z) := by
      cases e : F.seenAt w q m <;> rw [e] at v
      · contradiction
      exact congrArg some v
    unfold seenAt at l
    obtain ⟨i,_,a,⟨g,r⟩,b⟩ := Earlier.used l
    exact ⟨i,z,g,inRange,a,r,b,rfl⟩
  contradiction

end Almanac

namespace CommonSite
variable (h : CommonSite F r w v q)
include h

theorem send_post {x : Pay.Packet (Content p M V)} (yes : F.newer w q m=some x) :
    F.newer v q m=some x := by
  obtain ⟨i,z,_,k,le,a,b,rfl⟩ := Almanac.witnessed yes
  rw [Almanac.newer_visit h.second le ((h.age_iff le).mp a) k,h.post_exact le b]
  rfl

theorem same_newer : F.newer w q=F.newer v q :=
  funext fun _ => option_eq fun _ => ⟨h.send_post,h.symm.send_post⟩

end CommonSite
end
end GSH.Mixed.Cold
