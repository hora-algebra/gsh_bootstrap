module

public import GSH.Mixed.RearRay

@[expose] public section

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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}

namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem later (start : r≤i) (e : i+r'=i'+r)
    (u : F.Later m w i j) :
    ∃ j', j+r'=j'+r ∧ F.Later m v i' j' := by
  obtain ⟨lt,a,k⟩ := u
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show r≤j by omega)
  have eq : r+d+r'=r'+d+r := by omega
  have := h.offset start (Nat.le_add_right ..) e eq
  exact ⟨_,eq,by omega,(h.routes.attend _).mp a,by omega⟩

theorem ambient (start : r≤i) (e : i+r'=i'+r)
    (u : F.Ambient m w i j) :
    ∃ j', j+r'=j'+r ∧ F.Ambient m v i' j' := by
  obtain ⟨k,b,a,l,c⟩ := u
  have := b.1
  obtain ⟨k',g,y⟩ := h.later start e b
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show r≤j by omega)
  have eq : r+d+r'=r'+d+r := by omega
  have step : (F.changed w).next k+r'=(F.changed v).next k'+r := by
    have z := h.routes.steps (k-r) 1
    rwa [show r+(k-r)=k by omega,show r'+(k-r)=k' by omega] at z
  exact ⟨_,eq,k',y,(h.live (Nat.le_add_right ..) eq).mp a,by omega,by omega⟩

theorem closes (size : b≤L) (known : c.Known L (erase w)) (start : r≤c.output)
    (e : c.Shift c' r r') (u : F.EndOK (B:=lamp) Z m w c) :
    F.EndOK (B:=lamp) Z m v c' := by
  have east (t : D₀.E.Raw) :
      F.UsesEast m (c.output+PortRef.endBias c.data:Int) t w c.output →
      F.UsesEast m (c'.output+PortRef.endBias c'.data:Int) t v c'.output := by
    intro g j a₀
    have := e.output
    obtain ⟨k,d,p⟩ := h.symm.ambient (by omega) e.output.symm a₀
    rw [←e.data,show (j:Int)-(c'.output+PortRef.endBias c.data)=
      (k:Int)-(c.output+PortRef.endBias c.data) by omega]
    exact g _ p
  refine ⟨h.valid,?_⟩
  have v₀ := u.2
  have d : c'.east=c.east := by rw [PortRef.east,PortRef.east,e.kind,e.saved]
  rw [d,←e.saved]
  cases t : c.east with
  | some y => rw [t] at v₀;exact east y v₀
  | none =>
    rw [t] at v₀
    obtain ⟨b₀,y,⟨j,p,i,x,k,n⟩,use⟩ := v₀
    have li : l≤i := by
      have pos : l<c.output := by have := h.wide;have := (F.measured _ h.ok).pos;omega
      have := h.suffix.start known pos
      have := known.long.1
      have := (span.bounded c.data.val.payload.y).2
      unfold PortRef.endBias at x
      split at x <;> omega

    obtain ⟨j',eq,a⟩ := h.later start e.output p
    have z := h.map eq
    refine ⟨b₀,y,⟨j',a,l'+(i-l),?_,by omega,
      h.suffix.dawn li (by omega) z n⟩,east _ use⟩
    rw [←e.data]
    have := h.map e.output
    omega


end Parted
end
end GSH.Mixed.Cold
