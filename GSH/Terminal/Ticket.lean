module

public import GSH.Terminal.Candidates

@[expose] public section

/-!
Decoding a proposed positive lift. The observed representative
of the terminal displacement may be negative, or may wrap
around the joint order. All predicates are unchanged.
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

def Right (S : Station K G) (b : Int) (t : S.tag) :=
  ∃ y i, S.F.R t y ∧ 0≤i ∧ i≤1 ∧ Close S.F.N 1 (b+G.D*i) y

theorem Right.unique (f : Right S b t) (h : Right S b t') : t=t' := by
  obtain ⟨y,i,l,lo,hi,d,e,q,eq⟩ := f
  obtain ⟨y',i',r,lo',hi',d',e',q',eq'⟩ := h
  apply S.B.eastFine (j:=i'-i) l r (by omega) (by omega)
  refine ⟨d'-d,by omega,by omega,?_⟩
  have a := Residues.congr_add eq.symm (rfl (a:=(G.D*(i'-i)+(d'-d))%S.F.N))
  rw [Int.add_assoc,a,←eq']
  apply congrArg (·%S.F.N)
  rw [Int.mul_sub];omega

def Visible (S : Station K G) (t : S.tag) (u : Int) :=
  S.B.west t u ∧ (S.F.info t).1=.positive

def Ticket (R₀ : Pilot.Registry S.tag num S.F.N)
    (step reach ρ span : Int) (t : S.tag) (u δ : Int) :=
  Visible S t u ∧ -ρ≤δ ∧ δ≤ρ ∧
    ∃ k, Guards.Proposal R₀.book R₀.m k t u ∧ span=reach+k*step+δ

theorem same_width (reg : Pilot.Registry S.tag num S.F.N)
    (eq : k%reg.width=k'%reg.width)
    (h : Guards.Proposal reg.book reg.m k t u) :
    Guards.Proposal reg.book reg.m k' t u := by
  have v : reg.book.order∣reg.width := Int.dvd_mul_right ..
  have m : reg.m t∣reg.width := Int.dvd_trans
    (Mix.Residues.mulAll.factor (reg.all _)) (Int.dvd_mul_left ..)
  refine ⟨?_,(Residues.down eq.symm m).trans h.localRead⟩
  exact (Carry.Close.of_eq_mod (Residues.down eq.symm v)).trans h.global

theorem Ticket.unique (s : 2*ρ<step) (a : Ticket R₀ step reach ρ w t u δ)
    (b : Ticket R₀ step reach ρ w t' v δ') :
    t=t' ∧ u=v ∧ δ=δ' := by
  obtain ⟨_,x,y,k,d,e⟩ := a
  obtain ⟨_,i,l,k',g,f⟩ := b
  have eq : k=k' := Near.identify (S:=step) (x:=w-reach) (by omega)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  subst k'
  have T := Option.some.inj (R₀.book.injective (i:=some t')
    (d.global.symm.trans g.global))
  subst t'
  exact ⟨rfl,d.localRead.symm.trans g.localRead,by omega⟩

theorem Ticket.change
    (base : Pilot.Basis (B:=S.B) R₀ step π.B)
    (eq : v%order N=w%order N)
    (a : Ticket R₀ step reach ρ v t u δ) :
    Ticket R₀ step reach ρ w t u δ := by
  obtain ⟨visible,h,k,i,p,e⟩ := a
  obtain ⟨z,m⟩ := Residues.difference (Residues.down eq (width N base))
  have e' : w=reach+(i-z*R₀.width)*step+δ := by
    rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm R₀.width]
    omega
  refine ⟨visible,h,k,_,same_width _ ?_ p,e'⟩
  rw [Int.sub_eq_add_neg,←Int.neg_mul,Int.add_mul_emod_self_right]

end
end GSH.Terminal
