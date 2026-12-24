# Short check of the counterexample: uses only the conjectured formula, the witness index k15.txt and digit strings.
import sys, pathlib
sys.set_int_max_str_digits(0)
k = int((pathlib.Path(__file__).parent / "k15.txt").read_text())
terms = [1, 2, 47, 160, 6070026, 47418729166667]
for n in range(7, 16):
    terms.append(((12 * terms[-1] + 5) * 10 ** (7 * 2 ** (n - 6)) + 11) // 12)
prefix, predicted = "".join(map(str, terms[:14])), terms[14]
q = str(k * (3 * k - 1) // 2)
assert q.startswith(prefix)
tail = q[len(prefix):]
assert tail[0] != "0" and int(tail) < predicted
print("prefix digits", len(prefix), "| predicted a(15) digits", len(str(predicted)), "| shorter pentagonal extension digits", len(tail))
print("extension", tail[:30], "...", tail[-30:])
