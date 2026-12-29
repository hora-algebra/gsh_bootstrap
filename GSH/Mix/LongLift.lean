module

public import GSH.Mix.Phases

@[expose] public section

/-!
Transferring a literal shifted position requirement to a residue of
the number of copies. The nominal position is fixed only after the
angular choices, and all of its actual variations are allowed.
-/

set_option autoImplicit false
namespace GSH.Mix.LongLift
open GSH.Mix.Residues

variable {A L B S q p l α r t : Int}

theorem start (aq : q ∣ A) (cop : Coprime S A) (sep : Coprime A L)
    (phase : t%q=(l+α)%q) (p r : Int) :
    ∃ x e, p+e*S=l+q*x+α ∧ (p+e*S)%A=t%A ∧ e%L=r%L := by
  obtain ⟨u,g⟩ := cop.scale (t-p)
  obtain ⟨e,h,v⟩ := sep.crt u r
  have temp := (congr_mul (x:=S) (y:=S) rfl h).trans g
  have pos : (p+e*S)%A=t%A := by
    rw [Int.mul_comm e S,show t=p+(t-p) by omega]
    exact congr_add rfl temp
  obtain ⟨x,eq⟩ := difference ((down pos aq).trans phase)
  exact ⟨x,e,by rw [Int.mul_comm q x]; omega,pos,v⟩

theorem propagate (aq : q ∣ A) (demand : S*L*(A/q) ∣ B)
    {x e X : Int}
    (eq : p+e*S=l+q*x+α) (position : (p+e*S)%A=t%A) (index : e%L=r%L)
    (classX : X%B=x%B) :
    ∃ E, p+E*S=l+q*X+α ∧ (p+E*S)%A=t%A ∧ E%L=r%L := by
  obtain ⟨k,same⟩ := difference (down classX demand)
  have kq := Int.mul_ediv_cancel' aq
  let E := e + k*L*A
  have eclass : E%A=e%A := Int.add_mul_emod_self_right _ _ _
  have edata : E%L=e%L := by
    rw [show E=e+k*A*L by unfold E;grind,Int.add_mul_emod_self_right]
  refine ⟨E,?_,?_,edata.trans index⟩
  · unfold E
    grind
  · have g := congr_mul (u:=S) (v:=S) eclass rfl
    exact (congr_add rfl g).trans position

/-- Equations (9.2) and (11.2) on every sufficiently large lift. -/
theorem reserve (aq : q∣A) (ps : 0<S) (pb : 0<B)
    (cop : Coprime S A) (sep : Coprime A L)
    (demand : S*L*(A/q) ∣ B)
    (phase : t%q=(l+α)%q) (p r : Int) :
    ∃ x₀, 0≤x₀ ∧ x₀<B ∧ ∀ x, x%B=x₀ → p<l+q*x+α →
      ∃ e, 0<e ∧ p+e*S=l+q*x+α ∧ (p+e*S)%A=t%A ∧ e%L=r%L := by
  obtain ⟨x,e,eq,pos,ix⟩ := start aq cop sep phase p r
  refine ⟨x%B,Int.emod_nonneg _ (Int.ne_of_gt pb),Int.emod_lt_of_pos _ pb,?_⟩
  intro X cls enough
  obtain ⟨E,new,a,b⟩ := propagate aq demand eq pos ix cls
  refine ⟨E,?_,new,a,b⟩
  by_cases h : 0<E
  · exact h
  have := Int.mul_nonpos_of_nonpos_of_nonneg (show E≤0 by omega) (Int.le_of_lt ps)
  omega

variable {I : Type}

theorem all_indices {m : I → Int} {u : List I}
    (aq : q∣A) (ps : 0<S) (pb : 0<B)
    (cop : Coprime S A) (apart : u.Pairwise (fun i j => Coprime (m i) (m j)))
    (sep : ∀ i, i ∈ u → Coprime A (m i))
    (demand : S*mulAll m u*(A/q) ∣ B)
    (phase : t%q=(l+α)%q) (p : Int) (addr : I → Int) :
    ∃ x₀, 0≤x₀ ∧ x₀<B ∧ ∀ x, x%B=x₀ → p<l+q*x+α →
      ∃ e, 0<e ∧ p+e*S=l+q*x+α ∧ (p+e*S)%A=t%A ∧
          ∀ i, i ∈ u → e%(m i)=addr i%(m i) := by
  obtain ⟨r,satisfy⟩ := simultaneous apart addr
  obtain ⟨x₀,lx,hx,hit⟩ := reserve aq ps pb cop (Coprime.all sep) demand phase p r
  refine ⟨x₀,lx,hx,?_⟩
  intro x ok long
  obtain ⟨e,pe,eq,pos,ix⟩ := hit x ok long
  exact ⟨e,pe,eq,pos,fun i hi => (down ix (mulAll.factor hi)).trans (satisfy i hi)⟩

/-- Choosing S=1 modulo all required factors gives the required
inverse. This also applies when A and q have large common factors. -/
theorem one_mod (h : S%A=1%A) : Coprime S A := by
  obtain ⟨u,e⟩ := difference h
  refine ⟨1,-u,?_⟩
  rw [Int.one_mul,Int.neg_mul]
  omega

def ceil (n q : Int) := -((-n)/q)

theorem complementary {n c x z P r₀ c' : Int}
    (pq : 0<q) (lo : 0≤α) (hi : α<q)
    (start : c=l+q*x+α) (finish : r₀=l+q*n)
    (pads : c'=c+q*(z*P)) :
    (c-l)/q=x ∧ n=x+ceil (r₀-c') q+z*P := by
  have g : ∀ a, (q*a+α)/q=a := by
    intro a
    rw [Int.add_comm,Int.add_mul_ediv_left _ _ (Int.ne_of_gt pq),Int.ediv_eq_zero_of_lt lo hi]
    omega
  constructor
  · rw [show c-l=q*x+α by omega,g]
  · unfold ceil
    rw [show -(r₀-c')=q*(x+z*P-n)+α by grind,g]
    omega

end GSH.Mix.LongLift
