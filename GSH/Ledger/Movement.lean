module

public import GSH.Ledger.Weights

@[expose] public section

/-!
The actual shift may be arbitrarily long. The only data
needed by the receiver are the bank phase on its own suffix,
the actual right displacement relative to the high origin
and a bounded correction in letters.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}
open Counter
variable {s : Counter.Scale} {f g : Face} {ξ η n b q z W Δ c₀ l₀ r₀ e χ p₀ a₀ s₀ : Int}
    {d : Driver L.sizes (q*s.W)}

theorem literal (ok : L.fits s) {t : a.F} (l : L.Left (a.onF t) x)
    (u : f.u=Counter.Core.lower s true ξ (L.encode x) i)
    (atCut : p₀+a₀+e=l₀+q*f.age s+χ)
    (cancel : L.pad (a.onF t)=d.bank.compensator (q*(ξ-s.W)+χ-(p₀-l₀+a₀))) :
    (∃ i, e=i*L.sizes.B) ∧ (∀ v, d.bank.read (v+e)=d.bank.read v) := by
  obtain ⟨j,k⟩ := L.plainLeft ok l u
  rw [cancel] at k
  exact d.bank.plain_left rfl atCut k

theorem regular_link (d : Driver L.sizes (q*s.W))
    (left : c₀=p₀+a₀+e) (period : e=j*L.sizes.B)
    (small : -(2*(q*s.W))≤a₀-(s₀-p₀) ∧ a₀-(s₀-p₀)≤2*(q*s.W))
    (r₀ : Int) (g : G) :
    L.Linked (d.bank.read (r₀-s₀)) (d.bank.read (r₀-c₀)) g :=
  L.static (tolerance (d.bank.unshifted left period small).symm) g

theorem moved_link (d : Driver L.sizes (q*s.W)) (ok : L.fits s)
    {t : a.A} (l : L.Left (a.onA t) x)
    (u : f.u=Counter.Core.lower s false ξ (L.encode x) i)
    (left : c₀=p₀+a₀+e) (atCut : p₀+a₀+e=l₀+q*f.age s+χ)
    (small : -(2*(q*s.W))≤q*ξ+χ-(s₀-l₀) ∧ q*ξ+χ-(s₀-l₀)≤2*(q*s.W))
    (r₀ : Int) {g : G} (away : ∀ h, p.role (a.onA t)=some h → g≠p.group h) :
    L.Linked (d.bank.read (r₀-s₀)) (d.bank.read (r₀-c₀)) g := by
  obtain ⟨j,k⟩ := L.ordinaryLeft ok l u
  have e₀ := d.bank.informed (r:=r₀) rfl left atCut k (L.left_range l).base small
  rw [Int.add_comm _ (L.lower x)] at e₀
  exact L.shifted l away (tolerance e₀.symm)

theorem terminal (d : Driver L.sizes (q*s.W)) (ok : L.fits s)
    {t : a.A} (l : L.Left (a.onA t) x)
    (u : f.u=Counter.Core.lower s false ξ (L.encode x) i)
    (left : c₀=p₀+a₀+e) (atCut : p₀+a₀+e=l₀+q*f.age s+χ)
    (small : -(3*(q*s.W))≤r₀-c₀+(q*ξ+χ-(s₀-l₀)) ∧
      r₀-c₀+(q*ξ+χ-(s₀-l₀))≤3*(q*s.W))
    (h : H) : ¬L.J (d.bank.read (r₀-s₀)) h := by
  obtain ⟨j,k⟩ := L.ordinaryLeft ok l u
  have eq := d.bank.informed_equation (r:=r₀) (s:=s₀) rfl left atCut k
  exact L.excludes_left l (tolerance (d.bank.terminal eq (L.left_range l).base small).symm)

theorem short (d : Driver L.sizes (q*s.W))
    (small : -(3*(q*s.W))≤w ∧ w≤3*(q*s.W))
    (h : H) : ¬L.J (d.bank.read w) h := by
  have eq : w-0=w-0+d.bank.Q*0+0+0*d.bank.B := by simp
  have n : 0<d.bank.N := L.sizes.np
  have z : -d.bank.N<0 ∧ 0<d.bank.N := by omega
  have u := d.bank.terminal eq z (by simpa only [Int.sub_zero,Int.add_zero] using! small)
  rw [Int.sub_zero] at u
  exact L.excludes_zero (tolerance u.symm)

end Layout
end
end GSH.Ledger

