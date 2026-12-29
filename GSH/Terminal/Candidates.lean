module

public import GSH.Terminal.Mismatch
public import GSH.Mix.Terminal

@[expose] public section

/-!
All prospective large cuts in a common coordinate frame,
with 0 at the first break. Keeping only the first 4d
visible letters at each proposed right is enough to bound
the list. No absolute origin occurs in this definition.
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

open Mix.Period

def colors (L : Orbit.Lamp A) (g : High.Line A) (q y : Int) :=
  ∃ u, L.step q g≤u ∧ u<L.step q g+L.m ∧ y=(L.base q g+u)%q

theorem color (a : L.allowed q g x u) : colors L g q (x%q) := by
  refine ⟨_,a.2.1,a.2.2,?_⟩
  have e : (x-u)%q=L.base q g := a.1
  rw [←e,Int.emod_add_emod,Int.sub_add_cancel]

theorem palette (L : Orbit.Lamp A) (g : High.Line A) (q : Int) :
    Mix.Small (colors L g q) L.m.toNat := by
  have h := Prefixes.interval (P:=fun i => L.step q g≤i ∧ i<L.step q g+L.m)
    L.pos (by intro x y h k;omega)
  apply (h.image (fun x => (L.base q g+x)%q)).implies
  rintro x ⟨u,d,e,rfl⟩
  exact ⟨u,⟨d,e⟩,rfl⟩

def bound (L : Orbit.Lamp A) := L.m.toNat*2+L.m.toNat*L.m.toNat

def cuts (L : Orbit.Lamp A) (o : Survey A) (d : Int) :=
  Mix.Terminal.Candidate o.letters (colors L o.phase o.q) (colors L)
    o.q L.Q d (4*d) 0

theorem list (L : Orbit.Lamp A) (o : Survey A) (d : Int)
    (large : L.Q<o.q) : Mix.Small (cuts L o d) (bound L) :=
  Mix.Terminal.count (Int.lt_trans L.qp large) large (Int.le_refl _)
    (palette ..) (fun _ _ _ _ _ => palette ..)

theorem brief (use : L.allowed o₀.q o₀.phase x α)
    (large : L.Q<o₀.q) (size : o₀.q≤d)
    (a : x≤0) (short : -x<o₀.q+L.Q) : cuts L o₀ d x :=
  ⟨by omega,a,color use,.inr (.inl (by omega))⟩

theorem changed (use : L.allowed o₀.q o₀.phase x α)
    (old : Least o₀.q o₀.phase) (size : o₀.q≤d)
    (a : x≤0) (exact : Same x 0 o₀.letters o₀.phase)
    (new : Prefixes.Word o₀.letters d (4*d) x g q)
    (change : o₀.phase≠g) (large : L.Q<q) (permitted : L.allowed q g x b) :
    cuts L o₀ d x := by
  have := old.1
  have p := Mix.Terminal.break_bound old size a exact new (by omega) change
  refine ⟨?_,a,color use,.inr (.inr ⟨_,_,new,large,color permitted,p⟩)⟩
  have := new.size;have := p.2;omega

theorem offset_same (w : L.allowed q g x α) (v : L.allowed q g y α) :
    x%q=y%q := by
  have f : (x-α)%q=(y-α)%q := w.1.trans v.1.symm
  simpa using Residues.congr_add f (rfl (a:=α%q))

end
end GSH.Terminal
