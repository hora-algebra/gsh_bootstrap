module

public import GSH.Lifted.Arms

@[expose] public section

/-!
Read the informed candidate at a matched angular tag.
On a low disagreement the true action is forced and the
claimed low answer must not be used. Otherwise the receiver
has all data needed to check its proposed action.
-/
set_option autoImplicit false
namespace GSH.Wiring
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto display : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ a p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}


def informedRead {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c) (j : Pitch π)
    (w₁ : N.Arm) (h : H) (y₀ tail : Int)
    (s t₀ : Screen) (test : S.tag → Prop) :=
  CountClock.Machine.decideJ (fun t =>
    N.forecast j w₁ (tail-(C₁.lead h+C₁.nominal h+y₀)) t ∧
    CountClock.Machine.authorized π s t₀ test t)

namespace Inlet
variable (src : Inlet C₁ N R₀ j g step x left c₀ t u e α h a₁)
    (dst : Outlet C₁ N R₀ j g step r c₀ t' h' w₁)
    (contact : N.Contact m pad (.long a₁) (.long w₁))

include src dst contact
theorem mismatch (ne : a₁.tag≠w₁.tag) :
    N.table.read m=Counter.Status.blank := by
  rw [contact.reads]
  · rw [CountClock.Machine.intended,CountClock.Machine.Sender.inc,
      CountClock.Machine.Receiver.inc,src.actual.high,dst.name];rfl
  · intro i v a
    exact ne ((Option.some.inj v).trans (Option.some.inj a).symm)

theorem direct (same : t'=t) (ne : a₁.tag≠w₁.tag)
    (ok : CountClock.Machine.authorized π s t₀ Y₀ t)
    (count : r-left-tail=j.q*m+drop*(j.q*N.s.period))
    (near : -π.Z≤tail-(x-left+z) ∧ tail-(x-left+z)≤π.Z) :
    N.action j (r-(x+z)) s t₀ Y₀=some t ∧ N.table.read m=Counter.Status.blank := by
  refine ⟨?_,src.mismatch dst contact ne⟩
  rw [←src.tag] at ok ⊢
  exact contact.direct ne src.actual.high dst.name (dst.tag.trans (same.trans src.tag.symm))
    ok (u:=drop) (by omega) near

theorem active (low : a₁.tag=w₁.tag) (live : π.plain t=false)
    (angle : u+y₀=z) (count : r-left-tail=j.q*m+drop*(j.q*N.s.period))
    (near : -π.Z≤tail-(x-left+z) ∧ tail-(x-left+z)≤π.Z) :
    N.action j (r-(x+z)) s t₀ Y₀=informedRead C₁ N j w₁ h' y₀ tail s t₀ Y₀ ∧
    N.table.read m=N.answer w₁ := by
  have k : h=h' := Sum.inr.inj ((src.actual.high.symm.trans
    (congrArg N.name low)).trans dst.name)
  have eco : N.plain w₁.tag=false := by
    rw [←low,CountClock.Machine.state src.actual.high,src.tag,live]
  have c := contact.pair low
  refine ⟨?_,c.answer (z:=pad) contact.count⟩
  rw [informedRead,←k,src.lead,src.displacement,Int.add_assoc _ u y₀,angle]
  exact c.answerJ eco (z:=pad) contact.count (u:=drop) (by omega) near

theorem passive (together : t'=t) (idle : π.plain t=true) (angle : u+y₀=z) :
    N.action j (r-(x+z)) s t₀ Y₀=N.action j (r-(c₀+y₀)) s t₀ Y₀ ∧
    N.table.read m=Counter.Status.blank := by
  refine ⟨?_,contact.plain ⟨_,src.actual.high⟩ ⟨_,dst.name⟩ ?_⟩
  · rw [src.actual.answerJ (src.tag.symm ▸ idle) r (x+z)]
    rw [show x+z+e*step=c₀+y₀ by have := src.actual.cut;omega]
  · rw [CountClock.Machine.state dst.name,dst.tag,together,idle]

end Inlet
end
end GSH.Wiring
