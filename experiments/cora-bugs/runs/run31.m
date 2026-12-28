% run31: the findings of the road and traffic-prediction code, the CommonRoad and CommonOcean converters,
% falsify, the gradient of the STL robustness and two containment checks. CORA writes generated files into
% its models folder: run it on a copy of CORA.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
tmp = tempname; mkdir(tmp); cd(tmp);

% roads: two straight roads of 6 m segments, 4.7 m apart; the car database is positive up to 6.6 m
global F %#ok<GVMIS>
F = 's = load(which(''fArray_unitTest.mat'')); f = s.fArray; ';
R('road intersection', [F 'R1 = createPath(road(1,6,1),[0 0 0],0,2); R2 = createPath(road(1,6,1),[0 4.7 0],0,2); ' ...
    'db = intersection_database(R1,f,f.val.car,[3;0],0,[7.7;0],0); p = intersection(R1,R2,[1 0],[1 0],1,1,f,''car''); ' ...
    'out = sprintf(''database %.4f, intersection %.4f, filter %.2f m'', full(db), full(p), f.radius.rComb.car);']);
R('road segCenter', 'segCenter(createPath(road(4,5,2),[0 0 0],0,5),[2 3],[1 2]); out = ''no error'';');
global G %#ok<GVMIS>
G = 's.x = [0 5 10 15]; s.y = [0 0 0 0]; s.angle = [0 0 0 0]; ';
R('segmentCenter two segments', [G 'segmentCenter(s,[2 3],[1 2],4,2); out = ''no error'';']);
R('segmentCenter one deviation', [G 'segmentCenter(s,2,1,4,3); out = ''no error'';']);
R('road display', 'display(road(4,5,7)); out = ''no error'';');
R('getPolytopeForSegment', [G 'out = sprintf(''dim %d'', dim(getPolytopeForSegment(s,2,3,8,4)));']);
R('getSegmentsForManeuver', ['m.data.x = [0 20]; m.data.y = [0 2]; s = getSegmentsForManeuver(m,5); ' ...
    'out = sprintf(''first heading %.4f, atan2 %.4f'', s.angle(1), atan2(s.y(2)-s.y(1), s.x(2)-s.x(1)));']);
R('calculateCrashProbability', [F G 'c = Car(s,{[1 0 0]},1,2,5); calculateCrashProbability(c,c,f,''car''); out = ''no error'';']);
R('plotHistobars', 'plotHistobars(partition([0 10],5),[.1 .2 .3 .3 .1]); out = ''no error'';');
R('plotPositionDistribution', [G 'plotPositionDistribution(s,[1 0 0],1,2); out = ''no error'';']);

% CommonRoad: lanes y in [0,4] and [5,8] of 10 m; a triangle that drives to x = 10, 20; two goals
pt = @(x,y) sprintf('<point><x>%g</x><y>%g</y></point>', x, y);
ex = @(tag,v) sprintf('<%s><exact>%g</exact></%s>', tag, v, tag);
iv = @(tag,a,b) sprintf('<%s><intervalStart>%g</intervalStart><intervalEnd>%g</intervalEnd></%s>', tag, a, b, tag);
state = @(tag,x,t) ['<' tag '><position>' pt(x,0) '</position>' ex('orientation',0) ex('time',t) ex('velocity',1) '</' tag '>'];
lane = @(id,lo,hi,adj) sprintf('<lanelet id="%d"><leftBound>%s%s</leftBound><rightBound>%s%s</rightBound>%s</lanelet>', ...
    id, pt(0,hi), pt(10,hi), pt(0,lo), pt(10,lo), adj);
lanes = [lane(1,0,4,'') lane(2,5,8,'<adjacentRight ref="1" drivingDir="same"/>')];
triangle = ['<shape><polygon>' pt(-1,-1) pt(1,-1) pt(0,1) '</polygon></shape>'];
states = arrayfun(@(k) state('state',10*k,k), 1:7, 'UniformOutput', false);
moving = ['<dynamicObstacle id="3">' triangle state('initialState',0,0) '<trajectory>' states{:} ...
    '</trajectory></dynamicObstacle>'];
short = ['<dynamicObstacle id="3">' triangle state('initialState',0,0) '<trajectory>' states{1:2} '</trajectory></dynamicObstacle>'];
goals = ['<planningProblem id="4">' state('initialState',0,0) ...
    '<goalState>' iv('time',1,2) iv('velocity',1,2) '</goalState><goalState>' iv('time',5,6) iv('velocity',3,4) '</goalState></planningProblem>'];
occupancy = ['<dynamicObstacle id="3"><shape><rectangle><length>2</length><width>1</width></rectangle></shape>' state('initialState',0,0) ...
    '<occupancySet><occupancy><shape><rectangle><length>2</length><width>1</width></rectangle></shape>' ex('time',1) '</occupancy></occupancySet></dynamicObstacle>'];
road_ = @(body) ['<commonRoad commonRoadVersion="2020a" timeStepSize="0.1">' body '</commonRoad>'];
ocean = @(body) ['<commonOcean commonOceanVersion="2022a" timeStepSize="0.1">' body '</commonOcean>'];
files = {'lanes', road_(lanes); 'moving', road_(moving); 'goals', road_(goals); ...
    'omoving', ocean(moving); 'ogoals', ocean(goals); 'occupancy', ocean(occupancy); 'oshort', ocean(short)};
for k = 1:size(files,1)
    fid = fopen(fullfile(tmp, [files{k,1} '.xml']), 'w'); fwrite(fid, files{k,2}); fclose(fid);
end

R('commonroad2cora lane gap', 's = commonroad2cora(fullfile(pwd,''lanes.xml''),''verbose'',false); out = sprintf(''boundary area %.4f, outside the road 26'', area(s{end}.set));');
for c = {'commonroad2cora', 'commonocean2cora'}
    name = c{1};
    if strcmp(name,'commonroad2cora'), prefix = ''; call = [name '(fullfile(pwd,''%s.xml''),''verbose'',false)'];
    else, prefix = 'o'; call = [name '(fullfile(pwd,''%s.xml''),false)']; end
    R([name ' polygon'], ['[~,d] = ' sprintf(call, [prefix 'moving']) '; x = cellfun(@(s) mean(vertices(s.set),2), d, ''UniformOutput'', false); x = [x{:}]; ' ...
        'out = sprintf(''x of the centers %s, trajectory 0 10 20 ...'', mat2str(x(1,1:3),3));']);
    R([name ' goals'], ['[~,~,~,g] = ' sprintf(call, [prefix 'goals']) '; t = ''none''; if isfield(g{2,1},''time''), t = ''set''; end; ' ...
        'out = sprintf(''first goal time [%g,%g] (file: [0.1,0.2]), second goal time %s'', infimum(g{1,1}.time), supremum(g{1,1}.time), t);']);
end
R('commonocean2cora occupancy', 'commonocean2cora(fullfile(pwd,''occupancy.xml''),false); out = ''no error'';');
R('commonocean2cora two states', 'commonocean2cora(fullfile(pwd,''oshort.xml''),false); out = ''no error'';');
for f = {'USA_MEC-1_20190129_T-22', 'USA_NYM-1_20190613_T-1'}
    R(['commonocean2cora ' f{1}], ['commonocean2cora(''' f{1} ''',false); out = ''no error'';']);
end

% falsify
global S %#ok<GVMIS>
S = ['sys = linearSys([-0.7 -2; 2 -0.7],[1;0]); params.tFinal = 1; params.U = zonotope(0,0.1); ' ...
    'spec = specification(polytope([1 0],100),''unsafeSet''); '];
R('linearSys falsify koopman point', ['rng(1); ' S 'params.R0 = interval([5;5],[5;5]); options.falsifyAlg = ''koopman''; ' ...
    '[res,fals] = falsify(sys,params,options,spec); out = sprintf(''res %d, x0 = %s, R0 = {(5,5)}'', res, mat2str(fals.x0'',4));']);
for alg = {'singleOpt', 'koopman', 'monteCarlo'}
    R(['linearSys falsify parmas ' alg{1}], ['rng(1); ' S 'params.R0 = interval([4;4],[5;5]); params.u = zeros(1,20); options.falsifyAlg = ''' alg{1} '''; ' ...
        'options.nrConstInp = 5; falsify(sys,params,options,spec); out = ''no error'';']);
end
R('nonlinearSys falsify parmas', ['rng(1); sys = nonlinearSys(''r31nl'',@(x,u) [-x(1)+u(1); -x(2)]); params.tFinal = 1; params.U = zonotope(0,0.1); ' ...
    'params.R0 = interval([4;4],[5;5]); params.u = zeros(1,20); spec = specification(polytope([1 0],100),''unsafeSet''); ' ...
    'options.nrConstInp = 5; falsify(sys,params,options,spec); out = ''no error'';']);
R('linearSys falsify unknown algorithm', [S 'params.R0 = interval([4;4],[5;5]); options.falsifyAlg = ''multiopt''; falsify(sys,params,options,spec); out = ''no error'';']);

% the gradient of the STL robustness
R('gradientRobustness release', ['x = stl(''x'',1); phi = release(x(1) < 0, x(1) > 1, interval(0,0.2)); X = [2 3 4]; t = [0 0.1 0.2]; ' ...
    '[~,g] = gradientRobustness(phi,X,t); d = zeros(1,3); for k = 1:3, e = zeros(1,3); e(k) = 1e-6; ' ...
    'd(k) = (gradientRobustness(phi,X+e,t) - gradientRobustness(phi,X-e,t))/2e-6; end; ' ...
    'out = sprintf(''gradient %s, central difference %s'', mat2str(g(:)'',4), mat2str(d,4));']);
R('gradientRobustness lenght', 'x = stl(''x'',2); gradientRobustness((x(1) < 1) & (x(2) < 1), [0 0; 0 0], [0 0.1]); out = ''no error'';');

% containment
R('conPolyZono contains empty', ['cPZ = conPolyZono(0,[0 1],eye(2),[1 0],-1.5,eye(2)); ' ...
    'out = sprintf(''contains(0.5) = %d, A = [1 0], b = -1.5 has no solution in the unit box'', contains(cPZ,0.5,''approx''));']);
R('polyZonotope contains cert', ['pZ = polyZonotope([0;0],eye(2),[],eye(2)); [res,cert] = contains(pZ,[0.5;0.5],''approx''); ' ...
    'out = sprintf(''res %d, cert %d'', res, cert);']);
