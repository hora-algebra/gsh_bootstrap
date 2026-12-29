module

public import GSH.Terminal.Unique

@[expose] public section

/-!
The intrinsic test is insensitive to the particular terminal
representative. This includes changes by complete pads in a
projected word.
-/
set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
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

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}


theorem repeated (eq : x%N.s.period=y%N.s.period) :
    N.trigger x t ↔ N.trigger y t := by
  have e := Carry.Close.of_eq_mod (Residues.down eq (Int.dvd_trans π.td N.s.controls))
  refine and_congr ?_ (N.window.pass_eq ?_ _)
  · exact ⟨fun q => by simpa only [Int.zero_add] using e.symm.trans q,
      fun q => by simpa only [Int.zero_add] using e.trans q⟩
  obtain ⟨k,rfl⟩ := Residues.difference eq
  rw [(N.s.padStep y k).1]
  apply Residues.congr_add _ rfl
  exact Residues.down (Int.add_mul_emod_self_left ..) N.window.div

theorem Survey.represent.test (ok : o₀.represent N j w) :
    N.trigger ((o₀.span-reach)/o₀.q) t ↔ N.trigger ((w-reach)/j.q) t := by
  apply repeated
  obtain ⟨k,e⟩ := Residues.difference (Residues.down ok.2 (turn N j))
  rw [ok.1,e,Int.mul_left_comm k j.q,show w+j.q*(k*N.s.period)-reach=
    w-reach+j.q*(k*N.s.period) by omega,Int.add_mul_ediv_left _ _ (Int.ne_of_gt j.pos),
    Int.add_mul_emod_self_right]

namespace Circuit
variable (W : Circuit L C₀ N)

theorem code (h : o₀.represent N j w)
    (e : Ticket W.reg W.step W.reach ρ o₀.span t u δ) :
    Ticket W.reg W.step W.reach ρ w t u δ := Ticket.change W.base h.2 e

theorem receipt (h : o₀.represent N j w)
    (e : Ticket W.reg W.step W.reach ρ w t u δ) :
    Ticket W.reg W.step W.reach ρ o₀.span t u δ := Ticket.change W.base h.2.symm e

end Circuit
end
end GSH.Terminal
