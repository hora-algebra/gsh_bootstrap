module

public import GSH.Terminal.Circuit

@[expose] public section

/-!
The pinning budget for a large presentation. The prospective
list and compared digits are computed before testing whether
the true reading matches any entry.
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
    {veto : Int → Prop} {Δ : Int → Prop}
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

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

structure Listed (o : Survey A) (z : Int)
    (t : S.tag) (u δ w : Int) : Prop where
  live : o.later=true
  large : L.Q<o.q
  size : o.q≤π.d
  ticket : Ticket W.reg W.step W.reach (4*π.d) o.span t u δ
  position : cuts L o π.d w
  phase : ∃ d, C₀.offset t=some d ∧ L.allowed o.q o.phase w d.val
  compare : hitNear S o z (W.guess δ w u)

def heading (o : Survey A) (δ w u : Int) :=
  o.head (W.guess δ w u)/G.D

def menu (o : Survey A) (z : Int) (x : Int) :=
  ∃ t u δ w, W.Listed o z t u δ w ∧ W.heading o δ w u=x

def display (o : Option (Survey A)) (z : Int) (x : Int) :=
  ∃ v, o=some v ∧ W.menu v z x

theorem chosen_count (o : Survey A) (z : Int) : Mix.Small (W.menu o z) (bound L) := by
  by_cases b : L.Q<o.q
  · let f := fun w x => ∃ t u δ, W.Listed o z t u δ w ∧ W.heading o δ w u=x
    have rate : ∀ w, Mix.Small (f w) 1 := by
      intro w
      apply Mix.Small.unique
      rintro x y ⟨t,u,δ,h,rfl⟩ ⟨t',v,d,k,rfl⟩
      obtain ⟨rfl,rfl,rfl⟩ := Ticket.unique W.large_step h.ticket k.ticket
      rfl
    have h := (list L o π.d b).bind (r:=f) (fun w _ => rate w)
    rw [Nat.mul_one] at h
    apply h.implies
    rintro x ⟨t,u,d,w,a,e⟩
    exact ⟨w,a.position,t,u,d,a,e⟩
  · apply Mix.Small.empty
    rintro x ⟨t,u,d,w,a,e⟩
    exact b a.large

theorem budget (o : Option (Survey A)) (z : Int) :
    Mix.Small (W.display o z) (bound L) := by
  cases o with
  | none => exact Mix.Small.empty (by rintro x ⟨_,e,_⟩;contradiction)
  | some a =>
    apply (W.chosen_count a z).implies
    rintro x ⟨v,e,b⟩
    exact (Option.some.inj e).symm ▸ b

def survives (o : Survey A) (z : Int) (t : S.tag) (u δ w : Int) :=
  W.Listed o z t u δ w ∧
    Pinning.passes S.B.W.P.A (W.display (some o) z) (z/G.D) (W.heading o δ w u)

theorem survives_true (h : W.Listed o₀ z t u δ w) (pos : W.guess δ w u= -z)
    (site : o₀.head (-z)=z) : W.survives o₀ z t u δ w := by
  refine ⟨h,?_⟩
  have e : W.heading o₀ δ w u=z/G.D := by rw [heading,pos,site]
  rw [e]
  exact Pinning.truePass _ ⟨_,rfl,t,u,δ,w,h,e⟩

end Circuit
end
end GSH.Terminal
