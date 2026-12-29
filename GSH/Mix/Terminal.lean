module

public import GSH.Mix.Prefixes

@[expose] public section

/-!
The finite list of prospective cuts in §14.3. The two ordinary or
small alternatives are counted together. The large alternative may
a priori choose a different phased word at every proposed cut.
-/

set_option autoImplicit false
namespace GSH.Mix.Terminal
open GSH.Mix.Period GSH.Mix.Prefixes GSH.Mix.Residues

variable {A : Type} {f g h : Int → A} {q v Q d L r x y : Int} {m : Nat}

def CloseToEnd (q v r x : Int) :=
  0≤r-x ∧ r-x<q+v-(Int.gcd q v : Int)

theorem phase_unique (pq : 0<q) (pv : 0<v)
    (a : CloseToEnd q v r x) (b : CloseToEnd q v r y)
    (left : x%q=y%q) (right : x%v=y%v) : x=y := by
  have direction : ∀ i j, CloseToEnd q v r i → CloseToEnd q v r j →
      i%q=j%q → i%v=j%v → ¬i<j := by
    intro i j hi hj eq eq' lt
    have aq : q∣j-i := by
      obtain ⟨k,e⟩ := difference eq.symm
      exact ⟨k,by rw [Int.mul_comm];omega⟩
    have av : v∣j-i := by
      obtain ⟨k,e⟩ := difference eq'.symm
      exact ⟨k,by rw [Int.mul_comm];omega⟩
    have cap := gap pq pv (show 0<j-i by omega) aq av
    unfold CloseToEnd at hi hj
    omega
  have first := direction _ _ a b left right
  have second := direction _ _ b a left.symm right.symm
  omega

theorem one_period (phase : Int) (_pq : 0<q) (r : Int) :
    Small (fun x => x%q=phase ∧ 0≤r-x ∧ r-x<q) 1 := by
  apply Small.unique
  rintro x y ⟨a,l,h⟩ ⟨c,j,k⟩
  exact band_unique (a.trans c.symm) (by omega)

theorem short_period (phase : Int) (pq : 0<q) (r : Int) :
    Small (fun x => x%q=phase ∧ 0≤r-x ∧ r-x<2*q) 2 := by
  apply ((one_period phase pq r).or (one_period phase pq (r-q))).implies
  rintro x ⟨a,l,h⟩
  by_cases first : r-x<q
  · exact Or.inl ⟨a,l,first⟩
  · exact Or.inr ⟨a,by omega,by omega⟩

def Different (f : Int → A) (right : (Int → A) → Int → Int → Prop)
    (q Q d L r x : Int) :=
  ∃ g v, Word f d L x g v ∧ Q<v ∧ right g v (x%v) ∧ CloseToEnd q v r x

def Candidate (f : Int → A) (left : Int → Prop)
    (right : (Int → A) → Int → Int → Prop) (q Q d L r x : Int) :=
   r-2*d≤x ∧ x≤r ∧ left (x%q) ∧
     (r-x<q ∨ r-x<q+Q ∨ Different f right q Q d L r x)

variable {left : Int → Prop} {right : (Int → A) → Int → Int → Prop}

theorem singleton (pq : 0<q) (pv : 0<v) (z w r : Int) :
    Small (fun x => x%q=z ∧ x%v=w ∧ CloseToEnd q v r x) 1 := by
  apply Small.unique
  rintro x y ⟨a,b,c⟩ ⟨d,e,g⟩
  exact phase_unique pq pv c g (a.trans d.symm) (b.trans e.symm)

theorem count_big (pq : 0<q) (long : 4*d≤L)
    (names : Small left m)
    (choices : ∀ g v, Least v g → Q<v → v≤d → Small (right g v) m) :
    Small (fun x => r-2*d≤x ∧ x≤r ∧ left (x%q) ∧ Different f right q Q d L r x)
      (m*m) := by
  by_cases ex : ∃ x, r-2*d≤x ∧ x≤r ∧ left (x%q) ∧ Different f right q Q d L r x
  · obtain ⟨x,lo,hi,_,g,v,word,large,_,_⟩ := ex
    have h := choices g v word.least large word.size
    have pool : ∀ z, left z → Small (fun i => ∃ w, right g v w ∧
        i%q=z ∧ i%v=w ∧ CloseToEnd q v r i) m := by
      intro z _
      have a := h.bind (r:=fun w i => i%q=z ∧ i%v=w ∧ CloseToEnd q v r i)
        (fun w _ => singleton pq word.least.1 z w r)
      simpa using a
    apply (names.bind (r:=fun z i => ∃ w, right g v w ∧
      i%q=z ∧ i%v=w ∧ CloseToEnd q v r i) pool).implies
    rintro y ⟨a,b,c,h,u,new,_,phase,near⟩
    obtain ⟨same,period⟩ := unique word new long (by omega)
    subst h
    subst u
    exact ⟨_,c,_,phase,rfl,rfl,near⟩
  · exact Small.empty (fun i h => ex ⟨i,h⟩)

theorem count (pq : 0<q) (big : Q<q) (long : 4*d≤L)
    (names : Small left m)
    (choices : ∀ g v, Least v g → Q<v → v≤d → Small (right g v) m) :
    Small (Candidate f left right q Q d L r) (m*2+m*m) := by
  have a := names.bind (r:=fun z i => i%q=z ∧ 0≤r-i ∧ r-i<2*q)
    (fun z _ => short_period z pq r)
  apply (a.or (count_big (f:=f) (r:=r) pq long names choices)).implies
  rintro y ⟨lo,hi,phase,short | small | other⟩
  · exact Or.inl ⟨_,phase,rfl,by omega,by omega⟩
  · exact Or.inl ⟨_,phase,rfl,by omega,by omega⟩
  · exact Or.inr ⟨lo,hi,phase,other⟩

/-- The break on a different phased word lies within precisely the
strict Fine–Wilf bound. -/
theorem break_bound (old : Least q g) (qmax : q≤d) (remaining : x≤r)
    (actual : Same x r f g) (new : Word f d L x h v) (long : 2*d≤L)
    (change : g≠h) : CloseToEnd q v r x := by
  have size := new.size
  refine ⟨by omega,?_⟩
  by_cases short : r-x<q+v-(Int.gcd q v : Int)
  · exact short
  apply False.elim
  apply change
  exact fine_wilf (l:=x) (r:=min r (x+L)) old.1 new.least.1 old.2.1 new.least.2.1
    (by omega) (fun i a b => (actual _ a (by omega)).symm.trans (new.agrees _ a (by omega)))

theorem same_necklace (old : Least q g) (actual : Same x r f g)
    (new : Word f d L x h q) (long : d≤L) (change : g≠h) :
    r-x<q := by
  by_cases first : r-x<q
  · exact first
  have bound := new.size
  exact False.elim (change (one_at (l:=x) (r:=x+q) old.1 old.2.1 new.least.2.1
    (by omega) (fun i a b => (actual _ a (by omega)).symm.trans (new.agrees _ a (by omega)))))

theorem extra (old : Least q g) (qmax : q≤d) (remaining : x≤r)
    (actual : Same x r f g) (new : Word f d L x h v) (long : 2*d≤L)
    (change : g≠h) (ok : left (x%q)) (rule : Q<v → right h v (x%v)) :
    Candidate f left right q Q d L r x := by
  have size := new.size
  have near := break_bound old qmax remaining actual new long change
  have cap := near.2
  refine ⟨by omega,remaining,ok,Or.inr ?_⟩
  by_cases short : v≤Q
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h,v,new,by omega,rule (by omega),near⟩

open GSH.Mix.Microscopic

def FutureRule (Q : (Int → A) → Int → Prop) (k : Int) :=
  ∀ f g t, Same t (t+k) f g → Q g t → Q f t

variable {k t b M : Int} {P : (Int → A) → Int → Prop}

theorem actual_next (field : FutureRule P k) (old : Next (P g) x t)
    (actual : Same x r f g) (margin : t+k≤r) : Next (P f) x t := by
  have lo := old.2.1
  have existsF := field f g t (fun i a z => actual i (by omega) (by omega)) old.1
  refine ⟨existsF,lo,?_⟩
  intro u mark ge
  by_cases good : t≤u
  · exact good
  have markG := field g f u (fun i a z => (actual i (by omega) (by omega)).symm) mark
  exact old.2.2 u markG ge

theorem ordinary (field : FutureRule P k) (old : Next (P g) x t)
    (actual : Same x r f g) (remaining : x≤r)
    (k0 : 0≤k) (margin : t+k≤x+q) (size : q≤d)
    (forbidden : (t-x)%b≤M)
    (valid : ∀ u, Next (P f) x u → u≤x+d → M<(u-x)%b)
    (ok : left (x%q)) : Candidate f left right q Q d L r x := by
  have low := old.2.1
  by_cases short : r-x<q
  · exact ⟨by omega,remaining,ok,Or.inl short⟩
  have marker := actual_next field old actual (by omega)
  have hi := valid t marker (by omega)
  omega

end GSH.Mix.Terminal
