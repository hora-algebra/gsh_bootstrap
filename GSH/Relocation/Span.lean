module

public import GSH.Relocation.Carries
public import GSH.Relocation.LowAfter
public import GSH.Relocation.HighAfter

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

structure Span (F : Almanac T R s C L Y) (t v u : Geom.Tape A M Y g.d)
    (n m i i' q q' : Nat) : Prop where
  prefix₀ : Follow.ThroughPoint F t v q
  past : Late F v u n m
  pos : i+m=i'+n
  long : n+12*s.δ≤i
  next : (F.line t).next i+m=(F.line u).next i'+n
  pay : q+m=q'+n

open Dispatch PacketSpec Settling Assimilation Rejoin
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {G : Board K H Y g.d}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post : Option Nat}
    {x : Nat}

theorem Link.span (d : Link F t v u n m i i' fore aft)
    (ok : Authorized F S G t i x q ψ φ post msg)
    (lo : 12≤fore) (big : 1≤p.L.H) (hi : 3000*p.L.H+2300≤aft)
    (pay : q+m=q'+n) :
    Span F t v u n m i i' q q' := by
  have after := (Settling.live_after ok.route big).1
  have metric := F.measured _ d.old
  have c := Settling.spend ok.route metric
  have e := metric.cost_high ok.valid.2.1.1
  rw [ok.next] at e
  have enough := Nat.mul_le_mul_right s.δ hi
  rw [Nat.add_mul] at c enough
  obtain ⟨j,last,_,eq,_,_⟩ := d.extend (q:=q) (by omega)
  refine ⟨d.through (by omega),d.past,d.pos,d.long lo,?_,pay⟩
  rw [(eq.next (i:=i) (Or.inl rfl)).eq (by rw [ok.next];omega)]
  exact d.past.next d.pos (d.long (by omega))

namespace Span
variable (e : Span F t v u n m i i' q q')
include e

theorem alive (eq : j+m=j'+n) (lo : i≤j) (hi : j≤q)
    (live : Alive (F.line u) j') : Alive (F.line t) j := by
  obtain ⟨x,_,exp,_,last⟩ := e.prefix₀.copy
  have le : j≤x := by
    apply Nat.le_of_not_gt
    intro no
    have := (F.line t).ordered s.δ (Nat.le_trans (Nat.le_of_lt no) hi)
    omega
  have site := e.past.site eq (by have := e.long;omega)
  exact ⟨Nat.lt_of_le_of_lt le exp.live,(exp.same j le).trans (site.trans live.2)⟩

end Span

end
end GSH.Relocation
