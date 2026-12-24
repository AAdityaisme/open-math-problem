# Writes Conj/KimbReductionsExplicit.lean: the general lemma, then one namespace per entry. The claimed g.f.
# and the b-file lists are copied mechanically from oeis/*.json-derived claims.txt and bfiles/ (no hand transcription).
import re, sys
BLIM = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
claims = {l.split()[0]: l.split('G.f.:')[1].split('[_')[0].split(' - _')[0].strip().rstrip('.') for l in open('claims.txt')}
def bfile(A):
    return [int(l.split()[1]) for l in open(f'bfiles/b{A[1:]}.txt') if l.strip() and not l.startswith('#')]
def ps(s):  # claim text -> Lean PowerSeries ℚ term: N/D -> N * D⁻¹
    s = s.replace(' ', '')
    depth = 0
    for i, ch in enumerate(s):
        depth += ch == '('; depth -= ch == ')'
        if ch == '/' and depth == 0: cut = i
    n, d = s[:cut], s[cut+1:]
    t = lambda e: re.sub(r'(?<![A-Za-z])x(?![A-Za-z])', 'PowerSeries.X', e).replace('*', ' * ').replace('^', ' ^ ').replace('-', ' - ').replace('+', ' + ').replace('( - ', '(-').replace('  ', ' ').strip()
    N = t(n)
    if N.startswith('- '): N = '-' + N[2:]
    return f'({N}) *\n      ({t(d)})⁻¹'
HEAD = open('lean/head.lean').read()
out = [HEAD]
E = [
 # (A, c, coeff index, kind, extra, name-quote, offset shift)
 ('A192232', 1, 0, 'fib', None, 'Constant term of the reduction of n-th Fibonacci polynomial by x^2 -> x+1.', 0),
 ('A192235', 1, 0, 'cheb', None, 'Constant term of the reduction of the n-th 2nd-kind Chebyshev polynomial by x^2 -> x+1.', 0),
 ('A192352', 1, 0, 'half', 1, 'Constant term of the reduction of the polynomial p(n,x)=(1/2)((x+1)^n+(x-1)^n) by x^2->x+1.', 1),
 ('A192353', 1, 0, 'half', 2, 'Constant term of the reduction of the polynomial p(n,x)=(1/2)((x+2)^n+(x-2)^n) by x^2->x+1.', 1),
 ('A192354', 1, 1, 'half', 2, 'Coefficients of x in the reduction of the polynomial p(n,x)=(1/2)((x+2)^n+(x-2)^n) by x^2->x+1.', 1),
 ('A192355', 2, 0, 'half', 2, 'Constant term of the reduction of the polynomial p(n,x)=(1/2)((x+2)^n+(x-2)^n) by x^2->x+2.', 1),
 ('A192465', 2, 0, 'tri', ('n', '2*n'), 'Constant term of the reduction by x^2->x+2 of the polynomial p(n,x)=1+x^n+x^(2n).', 0),
 ('A192468', 3, 0, 'tri', ('n', '2*n'), 'Constant term of the reduction by x^2->x+3 of the polynomial p(n,x)=1+x^n+x^(2n).', 0),
 ('A192469', 3, 1, 'tri', ('n', '2*n'), 'Coefficient of x in the reduction by x^2->x+3 of the polynomial p(n,x)=1+x^n+x^(2n).', 0),
 ('A192471', 1, 0, 'tri', ('n', '2*n+1'), 'Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)=1+x^n+x^(2n+1).', 0),
 ('A192472', 1, 0, 'tri', ('n', '2*n+2'), 'Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)=1+x^n+x^(2n+2).', 0),
 ('A192474', 1, 0, 'tri', ('n+1', '2*n'), 'Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)=1+x^(n+1)+x^(2n).', 0),
 ('A192475', 1, 1, 'tri', ('n+1', '2*n'), 'Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x)=1+x^(n+1)+x^(2n).', 0),
]
import json
for A, c, j, kind, ex, name, sh in E:
    d = json.load(open(f'oeis/{A}.json')); d = d[0] if isinstance(d, list) else d['results'][0]
    assert d['name'].strip().rstrip('.') .replace('  ', ' ').startswith(name.rstrip('.').split(' (')[0][:60]), (A, d['name'])
    proj = '.1' if j == 0 else '.2'
    L = [f'\n/-! ## {A}: "{d["name"].strip()}" (offset 1) -/\n', f'namespace KimbRed.{A}', 'open Polynomial KimbRed\n']
    if kind == 'fib':
        L += ['/-- The Fibonacci polynomials, Mathematica `Fibonacci[n, x]`: F(0) = 0, F(1) = 1, F(n+2) = x F(n+1) + F(n). -/',
              'noncomputable def p : ℕ → ℤ[X]', '  | 0 => 0', '  | 1 => 1', '  | n + 2 => X * p (n + 1) + p n\n',
              f'/-- {A}(n): the constant term of the reduction of the n-th Fibonacci polynomial by x^2 -> x + 1. -/',
              f'noncomputable def a (n : ℕ) : ℤ := (red {c} (p n)).coeff {j}\n',
              'def w : ℕ → ℤ × ℤ', '  | 0 => (0, 0)', '  | 1 => (1, 0)', f'  | n + 2 => mulc {c} (0, 1) (w (n + 1)) + w n\n',
              f'theorem rep (n : ℕ) : Rep {c} (p n) (w n) := by',
              '  induction n using Nat.strong_induction_on with', '  | _ n ih =>', '  match n with',
              f'  | 0 => simpa [p, w] using Rep.C {c} 0', f'  | 1 => simpa [p, w] using Rep.C {c} 1',
              f'  | n + 2 => exact ((Rep.X {c}).mul (ih (n + 1) (by omega))).add (ih n (by omega))\n',
              f'theorem a_eq (n : ℕ) : a n = (w n){proj} := (rep n).coeff.{j+1}\n']
        wexpr = '(w (n + 1))' + proj
    elif kind == 'cheb':
        L += [f'/-- {A}(n): the constant term of the reduction of the Chebyshev polynomial U_n (Mathlib\'s `Chebyshev.U`) by x^2 -> x + 1. -/',
              f'noncomputable def a (n : ℕ) : ℤ := (red {c} (Chebyshev.U ℤ n)).coeff {j}\n',
              'def w : ℕ → ℤ × ℤ', '  | 0 => (1, 0)', '  | 1 => (0, 2)', f'  | n + 2 => mulc {c} (2, 0) (mulc {c} (0, 1) (w (n + 1))) - w n\n',
              f'theorem rep (n : ℕ) : Rep {c} (Chebyshev.U ℤ n) (w n) := by',
              '  induction n using Nat.strong_induction_on with', '  | _ n ih =>', '  match n with',
              f'  | 0 => simpa [w] using Rep.C {c} 1',
              f'  | 1 => simpa [w, mulc] using (Rep.C {c} 2).mul (Rep.X {c})',
              '  | n + 2 =>',
              f'    have h2 : Rep {c} (2 : ℤ[X]) (2, 0) := by simpa using Rep.C {c} 2',
              f'    have h1 : Rep {c} (Chebyshev.U ℤ ((n : ℤ) + 1)) (w (n + 1)) := by exact_mod_cast ih (n + 1) (by omega)',
              '    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.U_add_two, mul_assoc]',
              f'    exact (h2.mul ((Rep.X {c}).mul h1)).sub (ih n (by omega))\n',
              f'theorem a_eq (n : ℕ) : a n = (w n){proj} := (rep n).coeff.{j+1}\n']
        wexpr = '(w (n + 1))' + proj
    elif kind == 'half':
        k = ex
        L += [f'/-- p(n,x) = (1/2)((x+{k})^n + (x-{k})^n), built by its two-term recurrence (see `two_mul_p`). -/',
              'noncomputable def p : ℕ → ℤ[X]', '  | 0 => 1', '  | 1 => X', f'  | n + 2 => 2 * X * p (n + 1) - (X ^ 2 - {k*k}) * p n\n',
              f'/-- The entry\'s formula: 2 p(n,x) = (x+{k})^n + (x-{k})^n. -/',
              f'theorem two_mul_p (n : ℕ) : 2 * p n = (X + {k}) ^ n + (X - {k}) ^ n := by',
              '  induction n using Nat.strong_induction_on with', '  | _ n ih =>', '  match n with',
              '  | 0 => simp [p]; norm_num', '  | 1 => simp [p]; ring',
              '  | n + 2 =>', '    simp only [p]',
              f'    linear_combination (2 * X) * ih (n + 1) (by omega) - (X ^ 2 - {k*k}) * ih n (by omega)\n',
              f'/-- {A}(n), offset 1: the {"constant term" if j==0 else "coefficient of x"} of the reduction of p(n-1,x) by x^2 -> x + {c}. -/',
              f'noncomputable def a (n : ℕ) : ℤ := (red {c} (p (n - 1))).coeff {j}\n',
              'def w : ℕ → ℤ × ℤ', '  | 0 => (1, 0)', '  | 1 => (0, 1)',
              f'  | n + 2 => mulc {c} (2, 0) (mulc {c} (0, 1) (w (n + 1))) - mulc {c} (pw {c} (0, 1) 2 - ({k*k}, 0)) (w n)\n',
              f'theorem rep (n : ℕ) : Rep {c} (p n) (w n) := by',
              '  induction n using Nat.strong_induction_on with', '  | _ n ih =>', '  match n with',
              f'  | 0 => simpa [p, w] using Rep.C {c} 1', f'  | 1 => simpa [p, w] using Rep.X {c}',
              '  | n + 2 =>',
              f'    have h2 : Rep {c} (2 : ℤ[X]) (2, 0) := by simpa using Rep.C {c} 2',
              f'    have hk : Rep {c} ({k*k} : ℤ[X]) ({k*k}, 0) := by simpa using Rep.C {c} {k*k}',
              '    rw [p, mul_assoc]',
              f'    exact (h2.mul ((Rep.X {c}).mul (ih (n + 1) (by omega)))).sub',
              f'      ((((Rep.X {c}).pow 2).sub hk).mul (ih n (by omega)))\n',
              f'theorem a_eq (n : ℕ) : a (n + 1) = (w n){proj} := (rep n).coeff.{j+1}\n']
        wexpr = '(w n)' + proj
    else:
        e1, e2 = ex
        def rep_pow(e):
            if e == 'n': return ('X ^ n', f'pw {c} (0, 1) n', f'(Rep.X {c}).pow n', 'X ^ n')
            if e == 'n+1': return ('X ^ (n + 1)', f'mulc {c} (pw {c} (0, 1) n) (0, 1)', f'((Rep.X {c}).pow n).mul (Rep.X {c})', 'X ^ n * X')
            if e == '2*n': return ('X ^ (2 * n)', f'pw {c} (pw {c} (0, 1) 2) n', f'((Rep.X {c}).pow 2).pow n', '(X ^ 2) ^ n')
            if e == '2*n+1': return ('X ^ (2 * n + 1)', f'mulc {c} (pw {c} (pw {c} (0, 1) 2) n) (0, 1)', f'(((Rep.X {c}).pow 2).pow n).mul (Rep.X {c})', '(X ^ 2) ^ n * X')
            if e == '2*n+2': return ('X ^ (2 * n + 2)', f'mulc {c} (pw {c} (pw {c} (0, 1) 2) n) (pw {c} (0, 1) 2)', f'(((Rep.X {c}).pow 2).pow n).mul ((Rep.X {c}).pow 2)', '(X ^ 2) ^ n * X ^ 2')
        (t1, v1, r1, f1), (t2, v2, r2, f2) = rep_pow(e1), rep_pow(e2)
        L += [f'/-- p(n,x) = 1 + {t1.replace(" ", "")} + {t2.replace(" ", "")}. -/', f'noncomputable def p (n : ℕ) : ℤ[X] := 1 + {t1} + {t2}\n',
              f'/-- {A}(n), offset 1: the {"constant term" if j==0 else "coefficient of x"} of the reduction of p(n,x) by x^2 -> x + {c}. -/',
              f'noncomputable def a (n : ℕ) : ℤ := (red {c} (p n)).coeff {j}\n',
              f'def w (n : ℕ) : ℤ × ℤ := (1, 0) + {v1} + {v2}\n',
              f'theorem rep (n : ℕ) : Rep {c} (p n) (w n) := by',
              '  unfold p w',
              f'  have h1 : Rep {c} ({t1}) ({v1}) := by',
              (f'    rw [show ({t1} : ℤ[X]) = {f1} by ring]; exact {r1}' if t1 != f1 else f'    exact {r1}'),
              f'  have h2 : Rep {c} ({t2}) ({v2}) := by',
              f'    rw [show ({t2} : ℤ[X]) = {f2} by ring]; exact {r2}',
              f'  exact ((show Rep {c} (1 : ℤ[X]) (1, 0) by simpa using Rep.C {c} 1).add h1).add h2\n',
              f'theorem a_eq (n : ℕ) : a n = (w n){proj} := (rep n).coeff.{j+1}\n']
        wexpr = '(w (n + 1))' + proj
    gf = ps(claims[A])
    L += [f'/-- The conjecture as written in {A}: "Empirical G.f.: {claims[A]}" (g.f. of Σ_{{n≥1}} a(n) x^n). -/',
          'theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =',
          f'    {gf} := by',
          '  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]',
          '  ext (_ | _ | _ | _ | _ | _ | n) <;>',
          '    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,',
          "      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), a_eq, w, pw, mulc] <;> ring\n"]
    bf = bfile(A); nb = min(len(bf), BLIM)
    L += [f'/-- The b-file b{A[1:]}.txt, n = 1..{nb}{" (first "+str(nb)+" of "+str(len(bf))+" lines)" if nb < len(bf) else " (all of it)"}. -/',
          f'theorem bfile : (List.range {nb}).map (fun n => a (n + 1)) =', '    [' + ','.join(map(str, bf[:nb])) + '] := by',
          f'  rw [show (fun n => a (n + 1)) = fun n => {wexpr} from funext fun n => a_eq _]', '  decide +kernel\n',
          f'end KimbRed.{A}\n']
    out += [l for l in L if l != '']
out.append('\n'.join(f'#print axioms KimbRed.{A}.gf' for A, *_ in E) + '\n' + '\n'.join(f'#print axioms KimbRed.{A}.bfile' for A, *_ in E))
open(sys.argv[2] if len(sys.argv) > 2 else 'lean/KimbReductionsExplicit.lean', 'w').write('\n'.join(out) + '\n')
