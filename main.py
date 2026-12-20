import os
import sys

HIGH = bytes(d.bit_length() for d in range(256))
POP = bytes(d.bit_count() for d in range(256))
LOWCUT = tuple(~((1 << (d & -d).bit_length()) - 1) if d else ~255 for d in range(256))
HIGHCUT = tuple((1 << (HIGH[d] - 1)) - 1 if d else 0 for d in range(256))
BITIDX = [0] * 65536
for _i in range(16):
    BITIDX[1 << _i] = _i
PAIR = tuple(d if d.bit_count() == 2 else 0 for d in range(256))
MASK = [((1 << hi) - 1) & ~((1 << max(lo - 1, 0)) - 1) for lo in range(10) for hi in range(10)]
DIGIT = bytes(48 + HIGH[d] if d and d & (d - 1) == 0 else 63 for d in range(256))
LAYOUT = {}


def layout(n):
    got = LAYOUT.get(n)
    if got is not None:
        return got
    peers = []
    rowpeers = []
    colpeers = []
    for r in range(n):
        for c in range(n):
            rp = tuple(r * n + k for k in range(n) if k != c)
            cp = tuple(k * n + c for k in range(n) if k != r)
            rowpeers.append(rp)
            colpeers.append(cp)
            peers.append(rp + cp)
    units = [tuple(r * n + k for k in range(n)) for r in range(n)]
    units += [tuple(k * n + c for k in range(n)) for c in range(n)]
    dbit = [(1 << (i // n)) | (1 << (n + i % n)) for i in range(n * n)]
    full = (1 << n) - 1
    sep = (b' ' * (n - 1) + b'\n') * n
    rowbit = [1 << (i // n) for i in range(n * n)]
    colbit = [1 << (n + i % n) for i in range(n * n)]
    got = (peers, rowpeers, colpeers, tuple(units), dbit, rowbit, colbit, full, sep)
    LAYOUT[n] = got
    return got


def propagate(dom, lay, adj, queue, dirty, inq, stamp, naked):
    # Queue propagation: singleton peers, inequality bounds, hidden
    # singles on dirty units, and (when naked) naked pairs. Dirty-unit
    # marking is directional for peer removal when naked pairs are off:
    # removing a placed value from a peer cannot create a hidden single
    # in the unit that already contains the placed cell, so only the
    # peer's other unit is marked. inq is a stamp array reused across
    # calls, so a failed propagation needs no cleanup pass.
    peers, rowpeers, colpeers, units, dbit, rowbit, colbit, full, sep = lay
    stamp[0] += 1
    st = stamp[0]
    # returns 0 on success, conflict code otherwise:
    # >0: wiped cell +1 ; <0: -(unit index +1) with a value homeless
    for i in queue:
        inq[i] = st
    append = queue.append
    lowcut = LOWCUT
    highcut = HIGHCUT
    pair = PAIR
    bitidx = BITIDX
    pairs = []
    while True:
        for i in queue:
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return i + 1
            if d & (d - 1) == 0:
                keep = ~d
                if naked:
                    for p in peers[i]:
                        old = dom[p]
                        new = old & keep
                        if new != old:
                            if new == 0:
                                return p + 1
                            dom[p] = new
                            dirty |= dbit[p]
                            if inq[p] != st:
                                inq[p] = st
                                append(p)
                else:
                    for p in rowpeers[i]:
                        old = dom[p]
                        new = old & keep
                        if new != old:
                            if new == 0:
                                return p + 1
                            dom[p] = new
                            dirty |= colbit[p]
                            if inq[p] != st:
                                inq[p] = st
                                append(p)
                    for p in colpeers[i]:
                        old = dom[p]
                        new = old & keep
                        if new != old:
                            if new == 0:
                                return p + 1
                            dom[p] = new
                            dirty |= rowbit[p]
                            if inq[p] != st:
                                inq[p] = st
                                append(p)
            li, gi = adj[i]
            if li:
                cut = lowcut[d]
                for j in li:
                    old = dom[j]
                    new = old & cut
                    if new != old:
                        if new == 0:
                            return j + 1
                        dom[j] = new
                        dirty |= dbit[j]
                        if inq[j] != st:
                            inq[j] = st
                            append(j)
            if gi:
                cut = highcut[d]
                for j in gi:
                    old = dom[j]
                    new = old & cut
                    if new != old:
                        if new == 0:
                            return j + 1
                        dom[j] = new
                        dirty |= dbit[j]
                        if inq[j] != st:
                            inq[j] = st
                            append(j)
        queue.clear()
        moved = False
        while dirty:
            ub = dirty & -dirty
            dirty ^= ub
            unit = units[bitidx[ub]]
            once = twice = placed = 0
            if naked:
                pairs = []
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                    if d & (d - 1) == 0:
                        placed |= d
                    else:
                        pd = pair[d]
                        if pd:
                            pairs.append((pd << 6) | i)
            else:
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                    if d & (d - 1) == 0:
                        placed |= d
            if once != full:
                return -(bitidx[ub] + 1)
            hidden = once & ~twice & ~placed
            while hidden:
                bit = hidden & -hidden
                hidden ^= bit
                for i in unit:
                    if dom[i] & bit:
                        dom[i] = bit
                        dirty |= dbit[i]
                        if inq[i] != st:
                            inq[i] = st
                            append(i)
                        moved = True
                        break
            if naked and len(pairs) > 1:
                for a in range(len(pairs)):
                    ea = pairs[a]
                    da = ea >> 6
                    for b in range(a):
                        eb = pairs[b]
                        if (eb >> 6) == da:
                            keep = ~da
                            ca = ea & 63
                            cb = eb & 63
                            for p in unit:
                                if p == ca or p == cb:
                                    continue
                                old = dom[p]
                                new = old & keep
                                if new != old:
                                    if new == 0:
                                        return p + 1
                                    dom[p] = new
                                    dirty |= dbit[p]
                                    if inq[p] != st:
                                        inq[p] = st
                                        append(p)
                                    moved = True
                            break
        if not moved:
            return 0


def search(dom, lay, adj, inq, stamp, weight, depth, naked_on):
    # Branch on fewest values per weight (dom/wdeg). Weight starts at
    # 4x inequality degree; when a trial propagation wipes out, the
    # branch cell and the conflict cell (or whole conflict unit) gain
    # weight, so later branches avoid the same dead region.
    units = lay[3]
    dbit = lay[4]
    best = -1
    best_size = 0
    best_weight = 0
    pop = POP
    for i, d in enumerate(dom):
        if d & (d - 1):
            size = pop[d]
            w = weight[i]
            if best < 0 or size * (1 + best_weight) < best_size * (1 + w):
                best = i
                best_size = size
                best_weight = w
                if size == 2 and w >= 16:
                    # binary cell with high weight: scanning the rest
                    # almost never finds a better branch
                    break
    if best < 0:
        return dom
    naked = naked_on and depth < 3
    d = dom[best]
    while d:
        bit = d & -d
        d ^= bit
        trial = dom[:]
        trial[best] = bit
        res = propagate(trial, lay, adj, [best], dbit[best], inq, stamp, naked)
        if res == 0:
            got = search(trial, lay, adj, inq, stamp, weight, depth + 1, naked_on)
            if got is not None:
                return got
        else:
            # conflict learning: bump branch cell and conflict cell/unit
            weight[best] += 1
            if res > 0:
                weight[res - 1] += 1
            else:
                for i in units[-res - 1]:
                    weight[i] += 1
    return None


def solve_batch(data):
    nums = list(map(int, data.split()))
    pos = 1
    out = bytearray()
    for _ in range(nums[0]):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        m = n * n
        grid = nums[pos:pos + m]
        pos += m
        less = [[] for _ in range(m)]
        greater = [[] for _ in range(m)]
        edges = []
        degree = [0] * m
        for _ in range(k):
            a = nums[pos] * n + nums[pos + 1]
            b = nums[pos + 2] * n + nums[pos + 3]
            pos += 4
            less[a].append(b)
            greater[b].append(a)
            edges.append((a, b))
            degree[a] += 1
            degree[b] += 1
        weight = [4 * d for d in degree]
        lay = layout(n)
        full = lay[7]
        sep = lay[8]
        if k:
            lo = [1] * m
            hi = [n] * m
            for _ in range(n):
                changed = False
                for a, b in edges:
                    if lo[b] < lo[a] + 1:
                        lo[b] = lo[a] + 1
                        changed = True
                    if hi[a] > hi[b] - 1:
                        hi[a] = hi[b] - 1
                        changed = True
                if not changed:
                    break
            dom = [MASK[lo[i] * 10 + hi[i]] for i in range(m)]
        else:
            dom = [full] * m
        for i, v in enumerate(grid):
            if v:
                dom[i] = 1 << (v - 1)
        adj = list(zip(less, greater))
        naked_on = n >= 8
        inq = [0] * m
        stamp = [0]
        queue = [i for i in range(m) if (dom[i] & (dom[i] - 1)) == 0 or less[i] or greater[i]]
        propagate(dom, lay, adj, queue, (1 << (2 * n)) - 1, inq, stamp, naked_on)
        dom = search(dom, lay, adj, inq, stamp, weight, 0, naked_on)
        buf = bytearray(m * 2)
        buf[0::2] = bytes(dom).translate(DIGIT)
        buf[1::2] = sep
        out += buf
    return bytes(out)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    if os.path.isdir(in_dir):
        os.makedirs(out_dir, exist_ok=True)
        for name in os.listdir(in_dir):
            if name.endswith(".in"):
                with open(os.path.join(in_dir, name), "rb") as fh:
                    data = fh.read()
                with open(os.path.join(out_dir, name[:-3] + ".out"), "wb") as fh:
                    fh.write(solve_batch(data))
        os._exit(0)
    sys.stdout.buffer.write(solve_batch(sys.stdin.buffer.read()))


main()
