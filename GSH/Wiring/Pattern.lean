module

public import GSH.Wiring.Field

@[expose] public section

/-!
Only one small phase name or a bounded large offset is
visible to the angular calculations. This suffices to check
the selected position after any number of complete cycles.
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

open Mix.Period
variable {o : Option (Stamp L.Q)} {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)}

def Pattern (L : Orbit.Lamp A) (q : Int) (g : High.Line A) (x α : Int)
    (φ : Option (Necklaces.Name L.Q A × Stamp L.Q)) (o : Option (Stamp L.Q)) :=
  (∃ s : Short L.Q q g, φ=some (s.entry x) ∧ o=none) ∨
    L.Q<q ∧ φ=none ∧ ∃ w, o=some w ∧ (w.val:Int)=α ∧ L.allowed q g x α

theorem pattern (h : Least q g) (f : L.Q<q → L.allowed q g x α) :
    ∃ φ o, Pattern L q g x α φ o := by
  by_cases e : q≤L.Q
  · let v : Short L.Q q g := ⟨h,e⟩
    exact ⟨_,_,.inl ⟨v,rfl,rfl⟩⟩
  · have a := f (Int.lt_of_not_ge e)
    have b := L.permitted h (Int.lt_of_not_ge e) a
    have := L.look;have := L.kp;have := b.2.1
    let t := store (Q:=L.Q) α (Int.le_of_lt b.1) (by omega)
    exact ⟨_,_,.inr ⟨Int.lt_of_not_ge e,rfl,t,rfl,stored ..,a⟩⟩

theorem Pattern.repeat (a : Pattern L q g (left+α) α φ o)
    (x' : x=left+q*k+α) : Pattern L q g x α φ o := by
  have eq : (left+α)%q=x%q := by
    rw [x',show left+q*k+α=left+α+k*q by rw [Int.mul_comm q k];omega,
      Int.add_mul_emod_self_right]
  rcases a with ⟨s,b,d⟩ | ⟨v,b,w,c,f,l⟩
  · refine .inl ⟨s,?_,d⟩
    rw [b,Short.entry,Short.entry,s.congr eq]
  · exact .inr ⟨v,b,w,c,f,L.allowed_congr eq l⟩

theorem Pattern.covariant (a : Pattern L q g (z+x) α φ o) (p : Least q g) :
    Pattern L q (High.shift g z) x α φ o := by
  rcases a with ⟨s,b,d⟩ | ⟨v,b,w,c,f,l⟩
  · exact .inl ⟨s.shifted z,by rw [s.static];exact b,d⟩
  · exact .inr ⟨v,b,w,c,f,(L.allowed_shift p _).mpr l⟩

theorem Pattern.agree {β : Int}
    (a : Pattern L q f x α φ o) (b : Pattern L v g y β φ o) :
    (q=v ∧ q≤L.Q ∧ High.shift f x=High.shift g y) ∨
      (L.Q<q ∧ L.Q<v ∧ α=β) := by
  rcases a with ⟨s,e,_⟩|⟨l,e,u,i,k,_⟩ <;>
    rcases b with ⟨t,r,_⟩|⟨m,r,w,j,h,_⟩
  · have q := Option.some.inj (e.symm.trans r)
    exact .inl ⟨s.size t (congrArg Prod.fst q),s.small,s.exact t q⟩
  · rw [e] at r;contradiction
  · rw [e] at r;contradiction
  · exact .inr ⟨l,m,k.symm.trans ((congrArg (fun p : Stamp L.Q => (p.val:Int))
      (Option.some.inj (i.symm.trans j))).trans h)⟩

end
end GSH.Wiring
