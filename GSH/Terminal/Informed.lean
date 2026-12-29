module

public import GSH.Terminal.Survey

@[expose] public section

/-!
One list suffices when the combined report has its correct
fine and coarse labels. The direct screen omits both groups,
also when a group did not need to be informed.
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

def direct (S : Station K G) (t : S.tag) (o : Out p M V) (start : Option B) :=
  ((S.X.get (S.F.info t).2).query,Dispatch.request (S.west t) o,start)

def cover (C : Equipment S D Q) (z : Int) : Screen :=
  match S.F.read z with
  | none => .absent
  | some (a,b) => ⟨some (C.info a).informed.1, some (C.info b).informed.1, (C.info b).banned⟩

def indication (C : Equipment S D Q) (N : CountClock.Machine π I Y c)
    (B : Type) (j : Pitch π) (z m : Int) : Pulse.Extra (Call p M V) V B M K.n :=
  (N.action j m (cover C z) .absent (fun _ => True)).map fun t =>
    direct S t (S.east t) none

def informed (C : Equipment S D Q) (N : CountClock.Machine π I Y c)
    (B : Type) (z : Int) (o : Option (Survey A)) : Pulse.Extra (Call p M V) V B M K.n :=
  o.bind fun v =>
    if h : 0<v.q ∧ v.q≤π.d ∧ v.informed=true then
      indication C N B ⟨v.q,h.1,h.2.1⟩ z v.span
    else none

def Survey.represent (o : Survey A) (N : CountClock.Machine π I Y c) (j : Pitch π) (w : Int) :=
  o.q=j.q ∧ o.span%order N=w%order N

theorem Survey.represent.rep {o : Survey A} (v : o.represent N j w) :
    ∃ d, o.span=w+d*order N := by
  have a := Int.emod_add_mul_ediv o.span (order N)
  have b := Int.emod_add_mul_ediv w (order N)
  rw [v.2] at a
  refine ⟨o.span/order N-w/order N,?_⟩
  rw [Int.sub_mul,Int.mul_comm _ (order N),Int.mul_comm _ (order N)]
  omega

theorem Survey.represent.aligned {o : Survey A} (v : o.represent N j w) :
    N.view j o.span=N.view j w := by
  obtain ⟨k,e⟩ := v.rep
  obtain ⟨t,h⟩ := turn N j
  have clip : o.span=j.q*0+w+(k*t)*(j.q*N.s.period) := by
    rw [e,h,Int.mul_zero,Int.zero_add,Int.mul_comm (j.q*N.s.period),Int.mul_assoc]
  have r := N.drop j clip
  rwa [Int.mul_zero,Int.zero_add] at r

theorem stated (C : Equipment S D Q) (B : Type) (z : Int)
    {o : Survey A} (v : o.represent N j w) (yes : o.informed=true) :
    informed C N B z (some o)=indication C N B j z w := by
  have f : 0<o.q ∧ o.q≤π.d ∧ o.informed=true := by rw [v.1];exact ⟨j.pos,j.size,yes⟩
  simp only [informed,Option.bind_some,dite_eq_left f]
  have h : (⟨o.q,f.1,f.2.1⟩ : Pitch π)=j := by
    cases j; have := v.1; simp_all
  rw [h,indication,CountClock.Machine.action_equal v.aligned]
  rfl

theorem not_stated (C : Equipment S D Q) (N : CountClock.Machine π I Y c)
    (B : Type) (z : Int) {o : Survey A} (no : o.informed=false) :
    informed C N B z (some o)=none := by simp [informed,no]

end
end GSH.Terminal
