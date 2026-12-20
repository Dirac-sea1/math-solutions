"""Check the first witnesses printed in the note by direct iteration."""
if not __debug__:
    raise RuntimeError("This check needs assertions")

a = [0, 1, 1]
for j in range(3, 400_001):
    a.append(a[(j-1)//a[j-1]] + a[(j-2)//a[j-2]])
assert (a.index(39), a.index(40)) == (174488, 172516)
first = {}
for n in range(1, len(a) - 1):
    first.setdefault((a[n], a[n+1]), n)
indices = [(6,8), (10,36), (35,398), (262,8759), (3969,385440)]
for k, (rise, drop) in enumerate(indices):
    x, y = 2**k+1, 3*2**k
    assert first[x,x+1] == rise and first[y,y-1] == drop
    print(k, (x,x+1), rise, (y,y-1), drop)
print("PASS 10 first adjacent pairs and the inversion of 39 and 40")
