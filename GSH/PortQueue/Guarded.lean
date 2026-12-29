module

public import GSH.PortQueue.History

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Beacon
open Mix.Residues
variable {u₀ : Start p M V} {σ : Echo U} {h : Replacement p}
    {d₀ : EarlierOrder p M V} {i₀ k₀ : Nat}

namespace EchoTable

def localConsent (F : Almanac T R s C L (Record D M V b Aux)) (m : Nat)
    (w : Journal A M (Record D M V b Aux) g.d) (i j : Nat) :=
  ¬∃ k, i≤k ∧ k<j ∧ F.later m w i k

theorem localArc (F : Almanac T R s C L (Record D M V b Aux)) (m : Nat) :
    Arc (localConsent F m) := by
  apply (((F.lateTest m).between Arc.positive).map Not).iff
  intro w i j _ _
  unfold localConsent
  apply not_congr
  constructor
  · rintro ⟨_,x,_,a,b⟩
    exact ⟨_,x,b,a⟩
  rintro ⟨_,x,b,a⟩
  exact ⟨_,x,Nat.le_of_lt b,a,b⟩

theorem localOk (ok : Almanac.permitted L w) (e : a.Own c L (erase w)) :
    localConsent F m w c.output j ↔
    ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) → z.output<j →
      c.output<z.output → block (F.changed w) z.output≤block (F.changed w) c.output+m →
      U.tests (a.item c).goal z.ahead := by
  have proper (z : PortRef A M V D b Aux g.d) :
      U.tests (a.item c).goal z.ahead ↔
      U.tests (a.norm.blend c.norm).goal z.norm.ahead := by
    rw [e.blend F.length_pos]
    exact (a.norm_ok.target c.norm_ok).tests z.norm_ok.future
  constructor
  · intro good z z0 early lt close
    apply (proper z).mpr
    exact Classical.byContradiction fun bad => good ⟨_,Nat.le_of_lt lt,early,ok,lt,close,
      _,_,_,e.recorded F.opening_size,z0.norm F.length_pos,bad⟩
  rintro h ⟨_,_,early,_,lt,close,x,y,z,u,v,bad⟩
  obtain ⟨k,q,rfl,rfl⟩ := PortRef.reads_norm v
  rw [e.recorded F.opening_size] at u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj u)
  exact bad ((proper k).mp (h k q early lt close))

def laterConsent (F : Almanac T R s C L (Record D M V b Aux)) (m : Nat)
    (σ : Echo U) (w : Journal A M (Record D M V b Aux) g.d) (i j : Nat) :=
  let elapsed := capBlocks (Almanac.permitted L) F.changed (m+1) w i j
  ∀ a c : PortRef A M V D b Aux g.d, PortRef.recorded L (erase w) i=some (a,c) →
    ∀ k : Tick p, k.val+elapsed=m →
      σ k (U.name ((j:Int)%U.total) (a.blend c).goal)

theorem laterArc (F : Almanac T R s C L (Record D M V b Aux)) (m : Nat) (σ : Echo U) :
    Arc (laterConsent F m σ) :=
  ((F.recorded.capped (m+1)).two (F.ending.left.two (Marked.position U.pos).right Prod.mk)
    (fun e p₀ => ∀ a c, p₀.1=some (a,c) →
      ∀ k : Tick p, k.val+e=m → σ k (U.name p₀.2 (a.blend c).goal)))


theorem laterOk (ok : Almanac.permitted L w) (e : a.Own c L (erase w)) (pos : c.output≤j) :
    laterConsent F m σ w c.output j ↔ east F m w j a c σ := by
  have same : EqAt U 0 j (j%U.total) := EqAt.zero.mpr (Int.emod_emod _ _).symm
  have nm := (a.norm_ok.target c.norm_ok).name same
  rw [laterConsent,capBlocks,ite_eq_left ok,e.recorded F.opening_size,east,e.blend F.length_pos,nm]
  have le : block (F.changed w) c.output≤block (F.changed w) j :=
    (F.changed w).label_mono pos
  constructor
  · intro h k age
    exact h _ _ rfl k (by omega)
  intro h
  dsimp only
  intro x y eq k age
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact h k (by omega)

end EchoTable

end
end GSH.Mixed.Cold

