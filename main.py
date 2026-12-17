import os
import sys

HIGH = bytes(d.bit_length() for d in range(256))
POP = bytes(d.bit_count() for d in range(256))
LAYOUT = {}


def layout(n):
    got = LAYOUT.get(n)
    if got is not None:
        return got
    peers = []
    for r in range(n):
        for c in range(n):
            ps = [r * n + k for k in range(n) if k != c]
            ps += [k * n + c for k in range(n) if k != r]
            peers.append(ps)
    units = [[r * n + k for k in range(n)] for r in range(n)]
    units += [[k * n + c for k in range(n)] for c in range(n)]
    dbit = [(1 << (i // n)) | (1 << (n + i % n)) for i in range(n * n)]
    got = (peers, units, dbit)
    LAYOUT[n] = got
    return got


def propagate(dom, n, peers, units, dbit, less, greater, queue):
    inq = bytearray(len(dom))
    dirty = (1 << (2 * n)) - 1 if len(queue) > 1 else dbit[queue[0]]
    for i in queue:
        inq[i] = 1
    head = 0
    full = (1 << n) - 1
    while True:
        while head < len(queue):
            i = queue[head]
            head += 1
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return False
            if d & (d - 1) == 0:
                keep = ~d
                for p in peers[i]:
                    old = dom[p]
                    new = old & keep
                    if new != old:
                        if new == 0:
                            return False
                        dom[p] = new
                        dirty |= dbit[p]
                        if not inq[p]:
                            inq[p] = 1
                            queue.append(p)
            # i < j: j sits above the smallest value i can take
            if less[i]:
                cut = ~((1 << (d & -d).bit_length()) - 1)
                for j in less[i]:
                    old = dom[j]
                    new = old & cut
                    if new != old:
                        if new == 0:
                            return False
                        dom[j] = new
                        dirty |= dbit[j]
                        if not inq[j]:
                            inq[j] = 1
                            queue.append(j)
            # j < i: j sits below the largest value i can take
            if greater[i]:
                cut = (1 << (HIGH[d] - 1)) - 1
                for j in greater[i]:
                    old = dom[j]
                    new = old & cut
                    if new != old:
                        if new == 0:
                            return False
                        dom[j] = new
                        dirty |= dbit[j]
                        if not inq[j]:
                            inq[j] = 1
                            queue.append(j)
        # Rows and columns that changed since their last look: a value
        # with no home is a contradiction, a value with one home goes
        # there (hidden single).
        moved = False
        while dirty:
            ub = dirty & -dirty
            dirty ^= ub
            unit = units[ub.bit_length() - 1]
            once = twice = placed = 0
            for i in unit:
                d = dom[i]
                twice |= once & d
                once |= d
                if d & (d - 1) == 0:
                    placed |= d
            if once != full:
                return False
            hidden = once & ~twice & ~placed
            while hidden:
                bit = hidden & -hidden
                hidden ^= bit
                for i in unit:
                    if dom[i] & bit:
                        dom[i] = bit
                        dirty |= dbit[i]
                        if not inq[i]:
                            inq[i] = 1
                            queue.append(i)
                        moved = True
                        break
        if not moved:
            return True


def search(dom, n, peers, units, dbit, less, greater, weight):
    # Branch on the cell with the fewest values per unit of weight
    # (dom/wdeg): weight starts as the inequality degree and grows
    # each time a branch on that cell fails.
    best = -1
    best_size = 0
    best_weight = 0
    for i, d in enumerate(dom):
        size = POP[d]
        if size > 1:
            w = weight[i]
            if best < 0 or size * (1 + best_weight) < best_size * (1 + w):
                best = i
                best_size = size
                best_weight = w
    if best < 0:
        return dom
    d = dom[best]
    while d:
        bit = d & -d
        d ^= bit
        trial = dom[:]
        trial[best] = bit
        if propagate(trial, n, peers, units, dbit, less, greater, [best]):
            got = search(trial, n, peers, units, dbit, less, greater, weight)
            if got is not None:
                return got
        weight[best] += 1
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
        for _ in range(k):
            a = nums[pos] * n + nums[pos + 1]
            b = nums[pos + 2] * n + nums[pos + 3]
            pos += 4
            less[a].append(b)
            greater[b].append(a)
            edges.append((a, b))
        # Chain bounds: a run of t inequalities forces values apart by t,
        # so each cell starts between its longest chain ends.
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
        dom = [((1 << hi[i]) - 1) & ~((1 << (lo[i] - 1)) - 1) for i in range(m)]
        for i, v in enumerate(grid):
            if v:
                dom[i] = 1 << (v - 1)
        peers, units, dbit = layout(n)
        weight = [len(less[i]) + len(greater[i]) for i in range(m)]
        propagate(dom, n, peers, units, dbit, less, greater, list(range(m)))
        dom = search(dom, n, peers, units, dbit, less, greater, weight)
        for r in range(n):
            base = r * n
            for c in range(n):
                out.append(48 + HIGH[dom[base + c]])
                out.append(32 if c + 1 < n else 10)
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
