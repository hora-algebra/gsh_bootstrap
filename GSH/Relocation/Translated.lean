module

public import GSH.Relocation.Shortened
public import GSH.Mixed.PartedHigh
public import GSH.Later.Signs
public import GSH.Mixed.RoadAim

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}

theorem translated (ok : Authorized F₀ S G₀ t₀ i x q ψ φ post msg)
    (late : Late F₀ t₀ u₀ n m) (lo : n+2*s.δ≤i) (pos : i+m=i'+n)
    (out : Retains F₀ S G₀ t₀ u₀ i i' n m)
    (pay : q+m=q'+n) (live : x<q)
    (code : post=none ↔ post'=none) :
    Authorized F₀ S G₀ u₀ i' ((F₀.line u₀).next i') q' ψ φ post' msg ∧
    F₀.anchor S G₀ t₀ i+m=F₀.anchor S G₀ u₀ i'+n := by
  let y := (F₀.line u₀).next i'
  have m₀ := F₀.measured _ late.old
  have m₁ := F₀.measured _ late.new
  have road := late.road pos lo (Nat.le_of_lt ok.valid.2.1.1)
  have later : i<x := ok.next ▸ (F₀.line t₀).next_adv i
  have step : x+i'=y+i := by have := out.time;rw [ok.next] at this;unfold y;omega
  obtain ⟨k,rank,named⟩ := ok.rank
  have good := (rank_valid.mp rank).1
  have other := out.both.mp good
  refine ⟨⟨other.1,rfl,out.signal.symm.trans ok.desk,⟨ok.route.1,?_⟩,?_,⟨k,?_,named⟩,?_⟩,
    Later.anchor out pos⟩
  · have read := road.names m₀ m₁ (x-i) (q-i) msg.goal
    rw [show i+(x-i)=x by omega,show i+(q-i)=q by omega,
      show i'+(x-i)=y by omega,show i'+(q-i)=q' by omega] at read
    exact read.mp ok.route.2
  · have g₀ := ok.goal
    cases post <;> cases post' <;> cases ep : msg.goal <;>
      simp [Dossier.OnTarget,ep] at code g₀ ⊢
  · unfold Almanac.hRank requestedRank at rank ⊢
    rw [ite_eq_left good] at rank
    rw [ite_eq_left other]
    have first := out.first
    have now := F₀.le_visit _ _ good
    have eq := road.lineRank (p:=p) m₀ m₁ (F₀.first_bounds _ _ good).1 (Nat.le_of_lt later)
      (i':=F₀.firstAt S G₀ u₀ i') (by omega) step ⟨now,(search _ _ _).yes now⟩
    exact eq.symm.trans rank
  intro z
  rw [←out.sum,←out.amount]
  exact ok.pays _

end
end GSH.Relocation
